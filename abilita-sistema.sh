#!/bin/bash
# Raptor Hub: permette al pannello di cambiare rete, ora e server NTP, di spegnere e riavviare il Raspberry, di usare il suo Wi-Fi (rete di casa, rete di configurazione e Shelly nuovi), di fare il backup su chiavetta USB, di girare il tocco e il logo di accensione del monitor DSI e di
# gestire la VPN Tailscale. Si lancia una volta:
#   cd ~/Raptor-Hub && sudo bash abilita-sistema.sh
set -e
if [ "$(id -u)" != 0 ] || [ -z "$SUDO_USER" ] || [ "$SUDO_USER" = root ]; then
  echo "Lancialo con:  sudo bash abilita-sistema.sh"; exit 1
fi
AIUTANTE=/usr/local/sbin/casahub-sistema

cat > "$AIUTANTE" <<'FINE_PYTHON'
#!/usr/bin/python3 -I
"""Le sole operazioni da amministratore che Raptor Hub puo chiedere. Ogni valore viene ricontrollato qui."""
import http.server, ipaddress, json, os, re, shutil, subprocess, sys, time, urllib.request
from pathlib import Path

ATTESA = Path("/run/casahub-rete.json")     # modifica di rete in attesa di conferma
CONF_NTP = Path("/etc/systemd/timesyncd.conf.d/casahub.conf")
QUESTO = "/usr/local/sbin/casahub-sistema"
CAMPI = ("ipv4.method", "ipv4.addresses", "ipv4.gateway", "ipv4.dns")
SECONDI = 180
VERSIONE_AIUTANTE = 11
OGNI = ("15", "30", "60", "360")       # minuti fra due sincronizzazioni


def esegui(*comando, obbligatorio=True):
    r = subprocess.run(comando, capture_output=True, text=True, timeout=60)
    if r.returncode and obbligatorio:
        sys.exit((r.stderr or r.stdout).strip() or "comando fallito: " + comando[0])
    return r.stdout.strip()


SCELTA_AGGIORNA_VPN = Path("/etc/casahub-vpn-auto")   # l'aggiornamento automatico e gia stato scelto
STATO_VPN = Path("/run/casahub-vpn.json")   # a che punto e l'installazione di Tailscale
CHIAVE_VPN = Path("/usr/share/keyrings/tailscale-archive-keyring.gpg")
FONTE_VPN = Path("/etc/apt/sources.list.d/tailscale.list")


def nota_vpn(messaggio, errore=False):
    STATO_VPN.write_text(json.dumps({"messaggio": messaggio, "errore": errore}))
    STATO_VPN.chmod(0o644)


def installa_vpn():
    """I passi delle istruzioni ufficiali di pkgs.tailscale.com, per Raspberry Pi OS."""
    dati = dict(r.split("=", 1) for r in Path("/etc/os-release").read_text().splitlines() if "=" in r)
    sistema_, versione = dati.get("ID", "").strip('"'), dati.get("VERSION_CODENAME", "").strip('"')
    if sistema_ not in ("debian", "raspbian") or versione not in ("bookworm", "trixie"):
        raise RuntimeError(f"sistema non previsto: {sistema_} {versione}")
    base = f"https://pkgs.tailscale.com/stable/{sistema_}/{versione}"
    nota_vpn("Scarico la chiave di Tailscale...")
    for percorso, coda in ((CHIAVE_VPN, ".noarmor.gpg"), (FONTE_VPN, ".tailscale-keyring.list")):
        with urllib.request.urlopen(base + coda, timeout=60) as risposta:
            contenuto = risposta.read(100000)
        percorso.parent.mkdir(parents=True, exist_ok=True)
        percorso.write_bytes(contenuto)
        percorso.chmod(0o644)
    ambiente = dict(os.environ, DEBIAN_FRONTEND="noninteractive")
    for messaggio, comando in (("Aggiorno l'elenco dei programmi...", ["apt-get", "update"]),
                               ("Installo Tailscale (qualche minuto)...", ["apt-get", "install", "-y", "tailscale"]),
                               ("Avvio il servizio...", ["systemctl", "enable", "--now", "tailscaled"])):
        nota_vpn(messaggio)
        r = subprocess.run(comando, capture_output=True, text=True, timeout=1800, env=ambiente)
        if r.returncode:
            raise RuntimeError((r.stderr or r.stdout).strip()[-200:])
    if not subprocess.run(["tailscale", "set", "--auto-update"], capture_output=True, timeout=60).returncode:
        SCELTA_AGGIORNA_VPN.touch()            # di partenza Tailscale si tiene aggiornato da solo
    nota_vpn("Tailscale installato.")


def in_sottofondo(unita, *comando):
    esegui("systemctl", "reset-failed", unita, obbligatorio=False)
    esegui("systemd-run", "--collect", f"--unit={unita}", *comando)


def connessione():
    strade = json.loads(esegui("ip", "-j", "-4", "route", "show", "default") or "[]")
    if not strade:
        sys.exit("nessuna rete collegata")
    nome = esegui("nmcli", "-g", "GENERAL.CONNECTION", "device", "show", strade[0]["dev"])
    if not nome:
        sys.exit("questa rete non e gestita da NetworkManager")
    return nome


def leggi(nome):
    return {c: esegui("nmcli", "-g", c, "connection", "show", nome).replace(" ", "") for c in CAMPI}


def scrivi(nome, valori, *opzioni):
    argomenti = [x for c in CAMPI for x in (c, valori[c])]
    esegui("nmcli", "connection", "modify", *opzioni, nome, *argomenti)


def valori_nuovi(a):
    if a == ["dinamico"]:
        return {"ipv4.method": "auto", "ipv4.addresses": "", "ipv4.gateway": "", "ipv4.dns": ""}
    if len(a) != 5 or a[0] != "statico":
        sys.exit("richiesta non valida")
    try:
        ip, strada = ipaddress.IPv4Address(a[1]), ipaddress.IPv4Address(a[3])
        prefisso = int(a[2])
        rete = ipaddress.IPv4Network(f"{ip}/{prefisso}", strict=False)
        dns = [str(ipaddress.IPv4Address(x)) for x in a[4].split(",")]
    except ValueError:
        sys.exit("indirizzi non validi")
    if not (8 <= prefisso <= 30 and ip.is_private and strada in rete and strada != ip
            and ip not in (rete.network_address, rete.broadcast_address) and 1 <= len(dns) <= 3):
        sys.exit("indirizzi non compatibili fra loro")
    return {"ipv4.method": "manual", "ipv4.addresses": f"{ip}/{prefisso}",
            "ipv4.gateway": str(strada), "ipv4.dns": ",".join(dns)}


def ferma_timer():
    esegui("systemctl", "stop", "casahub-rete-annulla.timer", obbligatorio=False)


VIA_SHELLY = "casahub-shelly"       # collegamento temporaneo alla rete di uno Shelly nuovo


def accendi_wifi():
    esegui("rfkill", "unblock", "wifi", obbligatorio=False)
    if "country 00" in esegui("iw", "reg", "get", obbligatorio=False).split("phy#")[0]:
        esegui("iw", "reg", "set", "IT", obbligatorio=False)
    esegui("nmcli", "radio", "wifi", "on")


def reti_wifi():
    accendi_wifi()
    shelly, reti = [], []
    for riga in esegui("nmcli", "-t", "-f", "FREQ,SIGNAL,SSID", "device", "wifi", "list", "--rescan", "yes").splitlines():
        pezzi = riga.split(":", 2)
        if len(pezzi) != 3 or not pezzi[2]:
            continue
        freq, nome = pezzi[0].split()[0], pezzi[2].replace("\\:", ":").replace("\\\\", "\\")
        if re.fullmatch(r"(?i)shelly[A-Za-z0-9._-]{1,26}", nome):
            if nome not in shelly:
                shelly.append(nome)
        elif freq.isdigit() and int(freq) < 3000 and nome not in reti:
            reti.append(nome)
    print(json.dumps({"shelly": shelly, "reti": reti[:30]}))


def scollega_wifi():
    esegui("systemctl", "stop", VIA_SHELLY + "-via.timer", obbligatorio=False)
    esegui("nmcli", "connection", "delete", VIA_SHELLY, obbligatorio=False)
    if PRIMA_SHELLY.exists():             # il Wi-Fi era in uso: si torna alla rete di prima
        nome = PRIMA_SHELLY.read_text()
        PRIMA_SHELLY.unlink()
        esegui("nmcli", "--wait", "30", "connection", "up", nome, obbligatorio=False)


def collega_wifi(nome):
    if not re.fullmatch(r"(?i)shelly[A-Za-z0-9._-]{1,26}", nome):
        sys.exit("questa non e la rete di uno Shelly")
    accendi_wifi()
    scollega_wifi()
    if AP_ACCESO.exists():
        ap_giu()
    prima = attiva_su_wlan()
    if prima and prima != VIA_SHELLY:
        PRIMA_SHELLY.write_text(prima)
    # mai come strada verso internet: la rete di casa resta quella di prima
    esegui("nmcli", "connection", "add", "type", "wifi", "ifname", "wlan0", "con-name", VIA_SHELLY, "ssid", nome,
           "connection.autoconnect", "no", "ipv4.never-default", "yes", "ipv6.method", "disabled")
    esegui("systemd-run", "--collect", f"--unit={VIA_SHELLY}-via", "--on-active=150", QUESTO, "wifi-scollega")
    esegui("nmcli", "--wait", "30", "connection", "up", VIA_SHELLY)


# ---- Wi-Fi di casa e rete di configurazione di Raptor Hub

STATO_WIFI = Path("/run/casahub-wifi.json")        # a che punto e il collegamento: lo legge il pannello
RICHIESTA_WIFI = Path("/run/casahub-wifi-richiesta.json")
RETI_VISTE = Path("/run/casahub-reti.json")        # le reti viste prima di accendere la rete di Raptor Hub
AP_ACCESO = Path("/run/casahub-ap.json")
PRIMA_SHELLY = Path("/run/casahub-prima-shelly")
PASSWORD_AP = Path("/etc/casahub-ap.json")
CONNESSIONI = Path("/etc/NetworkManager/system-connections")
DNS_AP = Path("/etc/NetworkManager/dnsmasq-shared.d/casahub.conf")
SCHEDA = Path("/sys/class/net/wlan0/address")
AP, CASA_WIFI, LAVORO = "raptorhub-ap", "raptorhub-casa", "casahub-wifi-lavoro"
AP_IP, PORTA_PANNELLO = "10.42.0.1", 60000
PASSWORD_FABBRICA = "12345678"
PROVA_AP = 600                                      # secondi di rete di configurazione accesa per provarla


def leggi_json(file, senza):
    try:
        return json.loads(file.read_text())
    except (OSError, ValueError):
        return senza


def scrivi_file(file, testo, modo):
    nuovo = file.with_name(file.name + ".nuovo")
    nuovo.unlink(missing_ok=True)
    with os.fdopen(os.open(nuovo, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, modo), "w", encoding="utf-8") as f:
        f.write(testo)
    os.chmod(nuovo, modo)
    os.replace(nuovo, file)


def scrivi_stato(fase, rete="", messaggio=""):
    scrivi_file(STATO_WIFI, json.dumps({"fase": fase, "rete": rete, "messaggio": messaggio, "quando": time.time()}), 0o644)


def senza_barre(testo):
    """I due punti e le barre rovesciate come li scrive nmcli -t."""
    return re.sub(r"\\(.)", r"\1", testo)


def nome_ap():
    try:
        return "RaptorHub-" + SCHEDA.read_text().strip().replace(":", "")[-4:].upper()
    except OSError:
        return "RaptorHub"


def password_ap():
    return leggi_json(PASSWORD_AP, {}).get("password") or PASSWORD_FABBRICA


def attiva_su_wlan():
    return esegui("nmcli", "-g", "GENERAL.CONNECTION", "device", "show", "wlan0", obbligatorio=False)


def reti_salvate():
    """[(nome del collegamento, nome della rete)] delle reti Wi-Fi memorizzate, senza le nostre temporanee."""
    salvate = []
    for riga in esegui("nmcli", "-t", "-f", "TYPE,NAME", "connection", "show", obbligatorio=False).splitlines():
        tipo, _, nome = riga.partition(":")
        nome = senza_barre(nome)
        if tipo == "802-11-wireless" and nome not in (AP, VIA_SHELLY):
            ssid = esegui("nmcli", "-g", "802-11-wireless.ssid", "connection", "show", nome, obbligatorio=False)
            salvate.append((nome, senza_barre(ssid)))
    return salvate


def visibili():
    """Le reti che si vedono adesso, la piu forte per prima."""
    trovate = {}
    for riga in esegui("nmcli", "-t", "-f", "SIGNAL,SECURITY,SSID", "device", "wifi", "list", "--rescan", "yes",
                       obbligatorio=False).splitlines():
        pezzi = riga.split(":", 2)
        if len(pezzi) != 3 or not pezzi[2]:
            continue
        nome, segnale = senza_barre(pezzi[2]), int(pezzi[0]) if pezzi[0].isdigit() else 0
        if nome == nome_ap() or re.fullmatch(r"(?i)shelly[A-Za-z0-9._-]{1,26}", nome):
            continue
        if nome not in trovate or segnale > trovate[nome]["segnale"]:
            trovate[nome] = {"nome": nome, "segnale": segnale, "sicurezza": pezzi[1], "aperta": pezzi[1] in ("", "--")}
    return sorted(trovate.values(), key=lambda r: -r["segnale"])[:30]


def in_uso():
    """Il nome della rete di casa a cui il Wi-Fi e collegato adesso, oppure vuoto."""
    attiva = attiva_su_wlan()
    return next((ssid for nome, ssid in reti_salvate() if nome == attiva), "")


def muro(acceso):
    """Mentre e accesa la nostra rete, da li si arriva solo a DHCP, DNS e alla pagina di scelta: niente altro."""
    if shutil.which("nft"):
        esegui("nft", "delete", "table", "inet", "casahub_ap", obbligatorio=False)
        if acceso:
            regole = ("table inet casahub_ap {\n chain ingresso {\n  type filter hook input priority -10; policy accept;\n"
                      '  iifname "wlan0" ct state established,related accept\n'
                      '  iifname "wlan0" udp dport { 53, 67 } accept\n'
                      f'  iifname "wlan0" tcp dport {{ 53, 80, {PORTA_PANNELLO} }} accept\n'
                      '  iifname "wlan0" meta l4proto { icmp, ipv6-icmp } accept\n'
                      '  iifname "wlan0" drop\n }\n}\n')
            subprocess.run(["nft", "-f", "-"], input=regole, capture_output=True, text=True, timeout=30)
    elif shutil.which("iptables"):
        for _ in range(3):
            esegui("iptables", "-D", "INPUT", "-i", "wlan0", "-j", "CASAHUB_AP", obbligatorio=False)
        esegui("iptables", "-F", "CASAHUB_AP", obbligatorio=False)
        esegui("iptables", "-X", "CASAHUB_AP", obbligatorio=False)
        if acceso:
            esegui("iptables", "-N", "CASAHUB_AP", obbligatorio=False)
            for regola in (["-m", "conntrack", "--ctstate", "ESTABLISHED,RELATED"], ["-p", "udp", "-m", "multiport", "--dports", "53,67"],
                           ["-p", "tcp", "-m", "multiport", "--dports", f"53,80,{PORTA_PANNELLO}"], ["-p", "icmp"]):
                esegui("iptables", "-A", "CASAHUB_AP", *regola, "-j", "ACCEPT", obbligatorio=False)
            esegui("iptables", "-A", "CASAHUB_AP", "-j", "DROP", obbligatorio=False)
            esegui("iptables", "-I", "INPUT", "-i", "wlan0", "-j", "CASAHUB_AP", obbligatorio=False)


def testo_chiave(valore):
    """Un valore scritto come lo vuole un file di NetworkManager."""
    valore = valore.replace("\\", "\\\\")
    prima = len(valore) - len(valore.lstrip(" "))
    dopo = len(valore) - len(valore.rstrip(" ")) if valore.strip(" ") else 0
    return "\\s" * prima + valore[prima:len(valore) - dopo] + "\\s" * dopo


def byte_rete(nome):
    return "".join(f"{b};" for b in nome.encode())


def scrivi_connessione(nome, testo):
    CONNESSIONI.mkdir(parents=True, exist_ok=True)
    file = CONNESSIONI / (nome + ".nmconnection")
    scrivi_file(file, testo, 0o600)        # la password sta solo qui, leggibile dal solo amministratore
    esegui("nmcli", "connection", "load", str(file))


def connessione_ap():
    return (f"[connection]\nid={AP}\ntype=wifi\ninterface-name=wlan0\nautoconnect=false\n\n"
            f"[wifi]\nmode=ap\nssid={byte_rete(nome_ap())}\nband=bg\nchannel=6\n\n"
            f"[wifi-security]\nkey-mgmt=wpa-psk\nproto=rsn;\npairwise=ccmp;\ngroup=ccmp;\npmf=1\npsk={testo_chiave(password_ap())}\n\n"
            f"[ipv4]\nmethod=shared\naddress1={AP_IP}/24\n\n[ipv6]\nmethod=disabled\n")


def connessione_casa(nome, rete, password, nascosta, sicurezza):
    testo = (f"[connection]\nid={nome}\ntype=wifi\ninterface-name=wlan0\nautoconnect=true\n"
             "autoconnect-priority=10\nautoconnect-retries=0\n\n"
             f"[wifi]\nmode=infrastructure\nssid={byte_rete(rete)}\n" + ("hidden=true\n" if nascosta else ""))
    if password:
        solo_wpa3 = "WPA3" in sicurezza and "WPA2" not in sicurezza and "WPA1" not in sicurezza
        testo += f"\n[wifi-security]\nkey-mgmt={'sae' if solo_wpa3 else 'wpa-psk'}\npsk={testo_chiave(password)}\n"
    return testo + "\n[ipv4]\nmethod=auto\n\n[ipv6]\nmethod=auto\n"


def ap_su(prova=False):
    accendi_wifi()
    if not shutil.which("dnsmasq"):
        scrivi_stato("errore", "", "Manca il programma dnsmasq-base: rilancia abilita-sistema.sh con internet collegato")
        sys.exit("manca dnsmasq-base")
    if not AP_ACCESO.exists():       # con la nostra rete accesa non si vede piu niente: l'elenco si fa prima
        scrivi_file(RETI_VISTE, json.dumps(visibili()), 0o644)
    DNS_AP.parent.mkdir(parents=True, exist_ok=True)
    scrivi_file(DNS_AP, f"# Raptor Hub: dalla rete di configurazione ogni indirizzo porta qui\naddress=/#/{AP_IP}\n", 0o644)
    scrivi_connessione(AP, connessione_ap())
    scrivi_file(AP_ACCESO, json.dumps({"nome": nome_ap(), "fine": time.time() + PROVA_AP if prova else 0}), 0o644)
    muro(True)
    r = subprocess.run(["nmcli", "--wait", "30", "connection", "up", AP], capture_output=True, text=True, timeout=60)
    if r.returncode:
        ap_giu()
        scrivi_stato("errore", "", "La rete di Raptor Hub non si accende: " + (r.stderr or r.stdout).strip()[-150:])
        sys.exit(1)
    esegui("systemctl", "reset-failed", "casahub-portale", obbligatorio=False)
    esegui("systemd-run", "--collect", "--unit=casahub-portale", QUESTO, "portale", obbligatorio=False)


def ap_giu():
    esegui("systemctl", "stop", "casahub-portale", obbligatorio=False)
    esegui("nmcli", "connection", "down", AP, obbligatorio=False)
    esegui("nmcli", "connection", "delete", AP, obbligatorio=False)
    muro(False)
    AP_ACCESO.unlink(missing_ok=True)


def ricollega():
    """Prova le reti memorizzate che si vedono adesso."""
    viste = {r["nome"] for r in visibili()}
    for nome, ssid in reti_salvate():
        if ssid in viste and not subprocess.run(["nmcli", "--wait", "30", "connection", "up", nome],
                                               capture_output=True, text=True, timeout=60).returncode:
            return True
    return False


def ap_riprova():
    """Il router di casa puo essere tornato (per esempio dopo un blackout): si spegne un attimo e si prova."""
    if not reti_salvate() or "Station " in esegui("iw", "dev", "wlan0", "station", "dump", obbligatorio=False):
        return                        # nessuna rete di casa da provare, oppure qualcuno la sta usando
    ap_giu()
    time.sleep(3)
    if not ricollega():
        ap_su()


def rete_valida(rete, password):
    if not 1 <= len(rete.encode()) <= 32 or any(ord(c) < 32 for c in rete):
        return "Nome della rete non valido"
    if password and not (8 <= len(password) <= 63 or re.fullmatch(r"[0-9A-Fa-f]{64}", password)):
        return "La password di una rete Wi-Fi ha almeno 8 caratteri"
    if any(ord(c) < 32 for c in password):
        return "La password contiene caratteri non validi"
    return ""


def lavoro_in_corso():
    return subprocess.run(["systemctl", "is-active", "--quiet", LAVORO]).returncode == 0


def chiedi_collegamento():
    """La richiesta arriva dal pannello sull'ingresso, non sulla riga di comando: la password non si vede in giro."""
    try:
        x = json.loads(sys.stdin.read(2000))
        rete, password, nascosta = str(x["rete"]), str(x.get("password", "")), bool(x.get("nascosta"))
    except (ValueError, KeyError, TypeError):
        sys.exit("richiesta non valida")
    errore = rete_valida(rete, password)
    if errore:
        sys.exit(errore)
    if lavoro_in_corso():
        sys.exit("Sto gia lavorando sul Wi-Fi: aspetta un momento")
    scrivi_file(RICHIESTA_WIFI, json.dumps({"rete": rete, "password": password, "nascosta": nascosta}), 0o600)
    scrivi_stato("collego", rete)
    in_sottofondo(LAVORO, QUESTO, "casa-collega-ora")


def collega_casa():
    x = json.loads(RICHIESTA_WIFI.read_text())
    RICHIESTA_WIFI.unlink()
    rete, password = x["rete"], x["password"]
    time.sleep(3)                              # il pannello deve fare in tempo a rispondere
    era_ap, prima = AP_ACCESO.exists(), attiva_su_wlan()
    if prima in (AP, VIA_SHELLY):
        prima = ""
    if era_ap:
        ap_giu()
        time.sleep(3)
    accendi_wifi()
    sicurezza = next((r["sicurezza"] for r in visibili() if r["nome"] == rete), "")
    nuovo = f"{CASA_WIFI}-{time.time_ns() // 1000000}"     # mai lo stesso nome della rete di prima
    scrivi_connessione(nuovo, connessione_casa(nuovo, rete, password, x["nascosta"], sicurezza))
    uscita = ""
    for _ in range(2):
        r = subprocess.run(["nmcli", "--wait", "45", "connection", "up", nuovo], capture_output=True, text=True, timeout=60)
        uscita = "" if not r.returncode else (r.stderr or r.stdout).strip()
        if not uscita or "Secrets were required" in uscita:
            break
        visibili()                             # un'altra occhiata alle reti e si riprova
    if not uscita:
        for nome, _ssid in reti_salvate():     # restano le reti di altri, si toglie la nostra di prima
            if nome.startswith(CASA_WIFI) and nome != nuovo:
                esegui("nmcli", "connection", "delete", nome, obbligatorio=False)
        indirizzo = esegui("nmcli", "-g", "IP4.ADDRESS", "device", "show", "wlan0", obbligatorio=False)
        scrivi_stato("ok", rete, indirizzo.split("/")[0])
        return
    esegui("nmcli", "connection", "delete", nuovo, obbligatorio=False)
    if "Secrets were required" in uscita:
        perche = "Password sbagliata."
    elif "could not be found" in uscita or "No network with SSID" in uscita:
        perche = "Rete non trovata: forse è troppo lontana o spenta."
    else:
        perche = "Non riesco a collegarmi: controlla la password e che il router sia acceso."
    scrivi_stato("errore", rete, perche)
    if prima:
        esegui("nmcli", "--wait", "30", "connection", "up", prima, obbligatorio=False)
    elif era_ap:
        ap_su()


def cambia_password_ap():
    try:
        nuova = str(json.loads(sys.stdin.read(2000))["password"])
    except (ValueError, KeyError, TypeError):
        sys.exit("richiesta non valida")
    if not re.fullmatch(r"[ -~]{8,63}", nuova):
        sys.exit("La password va da 8 a 63 caratteri, senza lettere accentate")
    if nuova == PASSWORD_FABBRICA:
        PASSWORD_AP.unlink(missing_ok=True)
    else:
        scrivi_file(PASSWORD_AP, json.dumps({"password": nuova}), 0o600)


def portale():
    """Porta 80 sulla rete di configurazione: manda il telefono alla pagina di scelta del Wi-Fi e nient'altro."""
    dove = f"http://{AP_IP}:{PORTA_PANNELLO}/wifi"

    class Rimanda(http.server.BaseHTTPRequestHandler):
        timeout = 10

        def do_GET(self):
            pagina = f'<!doctype html><meta charset="utf-8"><title>Raptor Hub</title><a href="{dove}">Apri Raptor Hub</a>'.encode()
            self.send_response(302)
            self.send_header("Location", dove)
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(pagina)))
            self.end_headers()
            if self.command != "HEAD":
                self.wfile.write(pagina)
        do_HEAD = do_POST = do_GET

        def log_message(self, *a):
            pass

    for _ in range(20):
        try:
            servizio = http.server.ThreadingHTTPServer((AP_IP, 80), Rimanda)
            break
        except OSError:
            time.sleep(1)
    else:
        sys.exit("la porta 80 non si apre")
    os.setgroups([])                          # aperta la porta non serve piu essere amministratore
    os.setgid(65534)
    os.setuid(65534)
    servizio.serve_forever()


def comando_wifi(comando, a):
    """I comandi del Wi-Fi di casa e della rete di configurazione."""
    if comando == "ap-info" and not a:
        print(json.dumps({"nome": nome_ap(), "di_fabbrica": password_ap() == PASSWORD_FABBRICA,
                          "salvate": [s for _, s in reti_salvate()], "collegata": in_uso()}))
    elif comando == "casa-cerca" and not a:
        accendi_wifi()
        print(json.dumps(visibili()))
    elif comando == "casa-collega" and not a:
        chiedi_collegamento()
    elif comando == "casa-collega-ora" and not a:
        collega_casa()
    elif comando == "ap-su" and a in ([], ["prova"]):
        in_sottofondo(LAVORO, QUESTO, "ap-su-ora", *a)
    elif comando == "ap-su-ora" and a in ([], ["prova"]):
        ap_su(bool(a))
    elif comando in ("ap-giu", "ap-riprova") and not a:
        in_sottofondo(LAVORO, QUESTO, comando + "-ora")
    elif comando == "ap-giu-ora" and not a:
        ap_giu()
        time.sleep(3)
        if not esegui("ip", "-4", "route", "show", "default", obbligatorio=False):
            ricollega()
    elif comando == "ap-riprova-ora" and not a:
        ap_riprova()
    elif comando == "ap-password" and not a:
        cambia_password_ap()
    elif comando == "portale" and not a:
        portale()
    else:
        sys.exit("comando sconosciuto")


NOME_BACKUP = r"casahub-backup-[0-9A-Za-z_.-]{1,60}\.chb"
MONTA = Path("/run/casahub-usb")
MASSIMO_BACKUP = 50_000_000


def chiavetta():
    """La prima partizione leggibile di un disco USB che non sia quello del sistema."""
    dischi = json.loads(esegui("lsblk", "-J", "-p", "-o", "NAME,TYPE,TRAN,FSTYPE,MOUNTPOINT"))["blockdevices"]
    for disco in dischi:
        if disco.get("tran") != "usb" or disco.get("type") != "disk":
            continue
        parti = disco.get("children") or [disco]
        if any((p.get("mountpoint") or "") in ("/", "/boot", "/boot/firmware") for p in parti):
            continue
        for p in parti:
            if p.get("fstype") in ("vfat", "exfat", "ext4", "ext3", "ntfs"):
                return p
    sys.exit("Nessuna chiavetta USB trovata: inseriscila in una porta della Raspberry (formato FAT32 o exFAT)")


def con_chiavetta(scrittura, fai):
    """Collega la chiavetta, fa il lavoro e la scollega: dopo si puo togliere."""
    p = chiavetta()
    gia = p.get("mountpoint")
    cartella = Path(gia) if gia else MONTA
    if not gia:
        MONTA.mkdir(mode=0o700, exist_ok=True)
        tipo = ["-t", "ntfs3"] if p["fstype"] == "ntfs" else []
        esegui("mount", *tipo, "-o", "nosuid,nodev,noexec," + ("rw" if scrittura else "ro"), p["name"], str(MONTA))
    try:
        fai(cartella)
    finally:
        if not gia:
            esegui("sync")
            esegui("umount", str(MONTA), obbligatorio=False)


def usb_scrivi(nome):
    dati = sys.stdin.buffer.read(MASSIMO_BACKUP + 1)
    if len(dati) > MASSIMO_BACKUP:
        sys.exit("file troppo grande")

    def fai(cartella):
        prova = cartella / (nome + ".parziale")
        prova.unlink(missing_ok=True)
        with os.fdopen(os.open(prova, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), "wb") as f:
            f.write(dati)
            f.flush()
            os.fsync(f.fileno())
        os.replace(prova, cartella / nome)
    con_chiavetta(True, fai)


def usb_elenca():
    def fai(cartella):
        print(json.dumps([{"nome": f.name, "kb": max(1, f.stat().st_size // 1024)} for f in cartella.glob("casahub-backup-*.chb")
                          if re.fullmatch(NOME_BACKUP, f.name) and f.is_file() and not f.is_symlink()]))
    con_chiavetta(False, fai)


def usb_leggi(nome):
    def fai(cartella):
        try:
            with os.fdopen(os.open(cartella / nome, os.O_RDONLY | os.O_NOFOLLOW), "rb") as f:
                sys.stdout.buffer.write(f.read(MASSIMO_BACKUP))
        except OSError:
            sys.exit("backup non trovato sulla chiavetta")
    con_chiavetta(False, fai)


REGOLE_TOCCO = Path("/etc/udev/rules.d/91-casahub-tocco.rules")
INGRESSI = Path("/sys/class/input")
# la matrice di libinput per ogni giro dell'immagine (gli stessi gradi di "wlr-randr --transform")
MATRICI_TOCCO = {"0": "1 0 0 0 1 0", "90": "0 -1 1 1 0 0", "180": "-1 0 1 0 -1 1", "270": "0 1 0 -1 0 1"}
TOCCHI_DSI = ("Goodix", "ft5x06")


def gira_tocco(giro):
    """Scrive la regola del tocco del monitor DSI e fa rileggere il dispositivo, senza riavviare."""
    if giro not in MATRICI_TOCCO:
        sys.exit("giro non valido")
    REGOLE_TOCCO.parent.mkdir(parents=True, exist_ok=True)
    REGOLE_TOCCO.write_text("# Raptor Hub: il tocco del monitor DSI girato come l'immagine\n" + "".join(
        f'SUBSYSTEM=="input", KERNEL=="event*", ATTRS{{name}}=="*{nome}*", '
        f'ENV{{LIBINPUT_CALIBRATION_MATRIX}}="{MATRICI_TOCCO[giro]}", ENV{{WL_OUTPUT}}=""\n' for nome in TOCCHI_DSI))
    REGOLE_TOCCO.chmod(0o644)
    esegui("udevadm", "control", "--reload")
    for evento in sorted(INGRESSI.glob("event*")):
        try:
            nome = (evento / "device" / "name").read_text()
        except OSError:
            continue
        if any(t in nome for t in TOCCHI_DSI):
            for azione in ("remove", "add"):          # tolto e rimesso: lo schermo rilegge la regola
                esegui("udevadm", "trigger", f"--action={azione}", str(evento), obbligatorio=False)
                esegui("udevadm", "settle", obbligatorio=False)


TEMA_AVVIO = Path("/usr/share/plymouth/themes/raptor")      # il logo che si vede all'accensione


def gira_avvio(giro):
    """Gira il logo di accensione come il monitor; l'initramfs, dove sta la copia usata all'avvio, si rifa a parte."""
    if giro not in MATRICI_TOCCO:
        sys.exit("giro non valido")
    script = TEMA_AVVIO / "raptor.script"
    if not script.is_file():
        sys.exit("la schermata di avvio non e preparata")
    testo, quante = re.subn(r"(?m)^giro = \d+;$", f"giro = {giro};", script.read_text(encoding="utf-8"))
    if quante != 1:
        sys.exit("la schermata di avvio non e come prevista")
    (TEMA_AVVIO / "fatto").unlink(missing_ok=True)
    nuovo = script.with_name("raptor.script.nuovo")
    nuovo.write_text(testo, encoding="utf-8")
    nuovo.chmod(0o644)
    os.replace(nuovo, script)
    # se il lavoro e gia in corso non ne parte un altro: si accorge da solo che il logo e cambiato
    esegui("systemctl", "reset-failed", "casahub-avvio", obbligatorio=False)
    esegui("systemd-run", "--collect", "--unit=casahub-avvio", QUESTO, "avvio-rifai", obbligatorio=False)


def rifai_avvio():
    script, fatto = TEMA_AVVIO / "raptor.script", None
    while (testo := script.read_text(encoding="utf-8")) != fatto:
        subprocess.run(["update-initramfs", "-u", "-k", "all"], check=True)      # tutti i kernel: Pi 4 e Pi 5
        fatto = testo
    segno = TEMA_AVVIO / "fatto"
    segno.write_text(re.search(r"(?m)^giro = (\d+);$", fatto)[1] + "\n")
    segno.chmod(0o644)


def dopo_avvio(comando):
    """Spegne o riavvia; se si sta rifacendo il logo aspetta: interrotto a meta il sistema potrebbe non partire."""
    for _ in range(450):
        if subprocess.run(["systemctl", "is-active", "--quiet", "casahub-avvio"]).returncode:
            break
        time.sleep(2)
    esegui("systemctl", comando)


def main(argomenti):
    if not argomenti:
        sys.exit("manca il comando")
    comando, a = argomenti[0], argomenti[1:]
    if comando == "rete-applica":
        if ATTESA.exists():
            sys.exit("c'e gia una modifica di rete da confermare")
        dopo, nome = valori_nuovi(a), connessione()
        ATTESA.write_text(json.dumps({"nome": nome, "prima": leggi(nome), "dopo": dopo}))
        ATTESA.chmod(0o644)
        # prima si arma il ripristino, poi si applica (fra poco, per lasciar rispondere il pannello)
        esegui("systemd-run", "--collect", "--unit=casahub-rete-annulla", f"--on-active={SECONDI}", QUESTO, "rete-annulla")
        esegui("systemd-run", "--collect", "--on-active=3", "--timer-property=AccuracySec=1s", QUESTO, "rete-attiva")
    elif comando in ("rete-attiva", "rete-annulla", "rete-conferma"):
        if not ATTESA.exists():
            sys.exit("nessuna modifica di rete in attesa")
        x = json.loads(ATTESA.read_text())
        if comando == "rete-conferma":
            scrivi(x["nome"], x["dopo"])                      # ora resta anche dopo il riavvio
            ferma_timer()
            ATTESA.unlink()
        else:
            # --temporary: solo in memoria, un riavvio riporta comunque la rete di prima
            scrivi(x["nome"], x["dopo" if comando == "rete-attiva" else "prima"], "--temporary")
            esegui("nmcli", "connection", "up", x["nome"], obbligatorio=False)
            if comando == "rete-annulla":
                ATTESA.unlink()
                ferma_timer()
    elif comando == "ntp":
        tempi = ""                                    # senza opzione: intervallo automatico di Linux
        if a and a[0].startswith("--ogni="):
            minuti, a = a[0][7:], a[1:]
            if minuti not in OGNI:
                sys.exit("intervallo non valido")
            secondi = int(minuti) * 60
            tempi = f"PollIntervalMinSec={secondi - 30}\nPollIntervalMaxSec={secondi}\n"
        if not 1 <= len(a) <= 4 or not all(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9.:-]{0,252}", s) for s in a):
            sys.exit("server NTP non validi")
        CONF_NTP.parent.mkdir(parents=True, exist_ok=True)
        CONF_NTP.write_text("[Time]\nNTP=" + " ".join(a) + "\n" + tempi)
        CONF_NTP.chmod(0o644)
        esegui("systemctl", "enable", "systemd-timesyncd")     # riparte da solo a ogni avvio
        esegui("timedatectl", "set-ntp", "true")
        esegui("systemctl", "restart", "systemd-timesyncd")
    elif comando in ("spegni", "riavvia"):
        if a:
            sys.exit("richiesta non valida")
        # fra tre secondi, per lasciar rispondere il pannello
        esegui("systemd-run", "--collect", "--on-active=3", "--timer-property=AccuracySec=1s", QUESTO, comando + "-ora")
    elif comando in ("spegni-ora", "riavvia-ora") and not a:
        dopo_avvio("poweroff" if comando == "spegni-ora" else "reboot")
    elif comando == "avvio-gira" and len(a) == 1:
        gira_avvio(a[0])
    elif comando == "avvio-rifai" and not a:
        rifai_avvio()
    elif comando.startswith("vpn-"):
        if a:
            sys.exit("richiesta non valida")
        if comando == "vpn-installa":
            nota_vpn("Comincio l'installazione...")
            in_sottofondo("casahub-vpn-installa", QUESTO, "vpn-installa-ora")
        elif comando == "vpn-installa-ora":
            try:
                installa_vpn()
            except Exception as e:
                nota_vpn(f"Installazione non riuscita: {e}", True)
                sys.exit(1)
        elif comando == "vpn-su":
            # resta in attesa finche non si conferma l'accesso dal sito di Tailscale
            esegui("systemctl", "stop", "casahub-vpn-su", obbligatorio=False)
            in_sottofondo("casahub-vpn-su", "tailscale", "up", "--accept-dns=false", "--timeout=600s")
        elif comando in ("vpn-giu", "vpn-esci"):
            esegui("systemctl", "stop", "casahub-vpn-su", obbligatorio=False)
            esegui("tailscale", "down" if comando == "vpn-giu" else "logout")
        elif comando in ("vpn-auto-si", "vpn-auto-no"):
            esegui("tailscale", "set", "--auto-update" if comando == "vpn-auto-si" else "--auto-update=false")
            SCELTA_AGGIORNA_VPN.touch()
        else:
            sys.exit("comando sconosciuto")
    elif comando.startswith(("ap-", "casa-")) or comando == "portale":
        comando_wifi(comando, a)
    elif comando == "wifi-cerca" and not a:
        reti_wifi()
    elif comando == "wifi-collega" and len(a) == 1:
        collega_wifi(a[0])
    elif comando == "wifi-scollega" and not a:
        scollega_wifi()
    elif comando in ("usb-scrivi", "usb-leggi"):
        if len(a) != 1 or not re.fullmatch(NOME_BACKUP, a[0]):
            sys.exit("nome del backup non valido")
        (usb_scrivi if comando == "usb-scrivi" else usb_leggi)(a[0])
    elif comando == "usb-elenca" and not a:
        usb_elenca()
    elif comando in ("zigbee-ferma", "zigbee-avvia") and not a:
        esegui("systemctl", "stop" if comando == "zigbee-ferma" else "start", "zigbee2mqtt")
    elif comando == "tocco" and len(a) == 1:
        gira_tocco(a[0])
    elif comando == "ora-sincronizza":
        esegui("systemctl", "restart", "systemd-timesyncd")
    elif comando == "zona":
        if len(a) != 1 or not re.fullmatch(r"[A-Za-z_]+(/[A-Za-z0-9_+-]+){1,2}", a[0]) or not Path("/usr/share/zoneinfo", a[0]).is_file():
            sys.exit("fuso orario non valido")
        esegui("timedatectl", "set-timezone", a[0])
    else:
        sys.exit("comando sconosciuto")


if __name__ == "__main__":
    os.environ["PATH"] = "/usr/sbin:/usr/bin:/sbin:/bin"
    os.environ["LC_ALL"] = "C.UTF-8"          # i messaggi dei programmi si leggono sempre in inglese
    main(sys.argv[1:])
FINE_PYTHON
chown root:root "$AIUTANTE"; chmod 755 "$AIUTANTE"

# l'utente del pannello puo lanciare come amministratore solo quel programma
PROVA=$(mktemp)
echo "$SUDO_USER ALL=(root) NOPASSWD: $AIUTANTE" > "$PROVA"
visudo -cqf "$PROVA"
install -m 0440 -o root -g root "$PROVA" /etc/sudoers.d/casahub
rm -f "$PROVA"

# serve alla rete di configurazione per dare gli indirizzi ai telefoni (di solito c'e gia)
if ! command -v dnsmasq >/dev/null; then
  apt-get install -y dnsmasq-base || echo "Attenzione: manca dnsmasq-base: la rete di configurazione non si accendera."
fi

# Tailscale si tiene aggiornato da solo (una volta sola: poi vale la scelta fatta nel pannello)
if command -v tailscale >/dev/null && [ ! -f /etc/casahub-vpn-auto ]; then
  if tailscale set --auto-update >/dev/null 2>&1; then
    touch /etc/casahub-vpn-auto
    echo "Tailscale: aggiornamento automatico attivato."
  else
    echo "Attenzione: non sono riuscito ad attivare l'aggiornamento automatico di Tailscale."
  fi
fi

# il nome in rete: quello delle prime installazioni diventa raptorhub (un nome scelto da te resta)
VECCHIO="$(cat /etc/hostname 2>/dev/null || true)"
case "$VECCHIO" in
  [Tt]uya|raspberrypi)
    hostnamectl set-hostname raptorhub
    if grep -q '^127\.0\.1\.1' /etc/hosts; then
      sed -i 's/^127\.0\.1\.1.*/127.0.1.1\traptorhub/' /etc/hosts
    else
      printf '127.0.1.1\traptorhub\n' >> /etc/hosts
    fi
    if [ -d /etc/cloud ]; then       # la preparazione della scheda (cloud-init) non deve rimettere il vecchio
      mkdir -p /etc/cloud/cloud.cfg.d
      echo 'preserve_hostname: true' > /etc/cloud/cloud.cfg.d/99-raptorhub.cfg
      if [ -f /etc/cloud/templates/hosts.debian.tmpl ]; then
        sed -i 's/^127\.0\.1\.1.*/127.0.1.1 raptorhub/' /etc/cloud/templates/hosts.debian.tmpl
      fi
    fi
    systemctl restart avahi-daemon 2>/dev/null || true
    echo "Nome in rete cambiato da $VECCHIO a raptorhub."
    ;;
esac

# la schermata sul monitor all'accensione, al riavvio e allo spegnimento: se e quella di prima, si ridisegna
TEMA=/usr/share/plymouth/themes/raptor/raptor.script
PROGRAMMA="$(dirname "$(readlink -f "$0")")/casahub.py"
if [ -f "$TEMA" ] && [ -f "$PROGRAMMA" ] && grep -q -- '--aggiorna-avvio' "$PROGRAMMA" && ! grep -qx '# disegno 2' "$TEMA"; then
  echo "Aggiorno la schermata di avvio del monitor: ci vogliono alcuni minuti."
  if python3 "$PROGRAMMA" --aggiorna-avvio; then
    echo "Schermata di avvio aggiornata: si vede dal prossimo riavvio."
  else
    echo "Attenzione: non sono riuscito ad aggiornare la schermata di avvio."
  fi
fi

if [ -f /etc/systemd/timesyncd.conf.d/casahub.conf ]; then
  echo "Impostazioni dell'orologio gia presenti: le lascio come sono."
elif "$AIUTANTE" ntp ntp1.inrim.it ntp2.inrim.it; then
  echo "Orologio collegato ai server INRIM."
else
  echo "Attenzione: non sono riuscito a impostare il server NTP."
fi
echo "Fatto. Ricarica la pagina del pannello."
