#!/bin/bash
# Raptor Hub: permette al pannello di cambiare rete, ora e server NTP, di spegnere e riavviare il Raspberry, di usare il suo Wi-Fi per gli Shelly nuovi, di fare il backup su chiavetta USB, di girare il tocco e il logo di accensione del monitor DSI e di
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
import ipaddress, json, os, re, subprocess, sys, time, urllib.request
from pathlib import Path

ATTESA = Path("/run/casahub-rete.json")     # modifica di rete in attesa di conferma
CONF_NTP = Path("/etc/systemd/timesyncd.conf.d/casahub.conf")
QUESTO = "/usr/local/sbin/casahub-sistema"
CAMPI = ("ipv4.method", "ipv4.addresses", "ipv4.gateway", "ipv4.dns")
SECONDI = 180
VERSIONE_AIUTANTE = 9
OGNI = ("15", "30", "60", "360")       # minuti fra due sincronizzazioni


def esegui(*comando, obbligatorio=True):
    r = subprocess.run(comando, capture_output=True, text=True, timeout=60)
    if r.returncode and obbligatorio:
        sys.exit((r.stderr or r.stdout).strip() or "comando fallito: " + comando[0])
    return r.stdout.strip()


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


def collega_wifi(nome):
    if not re.fullmatch(r"(?i)shelly[A-Za-z0-9._-]{1,26}", nome):
        sys.exit("questa non e la rete di uno Shelly")
    accendi_wifi()
    scollega_wifi()
    # mai come strada verso internet: la rete di casa resta quella di prima
    esegui("nmcli", "connection", "add", "type", "wifi", "ifname", "wlan0", "con-name", VIA_SHELLY, "ssid", nome,
           "connection.autoconnect", "no", "ipv4.never-default", "yes", "ipv6.method", "disabled")
    esegui("systemd-run", "--collect", f"--unit={VIA_SHELLY}-via", "--on-active=150", "nmcli", "connection", "delete", VIA_SHELLY)
    esegui("nmcli", "--wait", "30", "connection", "up", VIA_SHELLY)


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
        else:
            sys.exit("comando sconosciuto")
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
    main(sys.argv[1:])
FINE_PYTHON
chown root:root "$AIUTANTE"; chmod 755 "$AIUTANTE"

# l'utente del pannello puo lanciare come amministratore solo quel programma
PROVA=$(mktemp)
echo "$SUDO_USER ALL=(root) NOPASSWD: $AIUTANTE" > "$PROVA"
visudo -cqf "$PROVA"
install -m 0440 -o root -g root "$PROVA" /etc/sudoers.d/casahub
rm -f "$PROVA"

if [ -f /etc/systemd/timesyncd.conf.d/casahub.conf ]; then
  echo "Impostazioni dell'orologio gia presenti: le lascio come sono."
elif "$AIUTANTE" ntp ntp1.inrim.it ntp2.inrim.it; then
  echo "Orologio collegato ai server INRIM."
else
  echo "Attenzione: non sono riuscito a impostare il server NTP."
fi
echo "Fatto. Ricarica la pagina del pannello."
