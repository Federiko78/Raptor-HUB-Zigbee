#!/usr/bin/env python3
"""Cerca la chiavetta WiFi di un inverter Zucchetti/ZCS Azzurro e legge i dati. SOLA LETTURA.

Uso:   python3 cerca-inverter.py [numero di serie della chiavetta] [indirizzo IP]

Si chiede all'inverter soltanto di leggere (funzione Modbus 3): qui dentro non esiste
nessun comando di scrittura. Non serve installare niente.
"""
import concurrent.futures
import re
import socket
import struct
import sys
import time

PORTA = 8899                 # la porta locale delle chiavette Solarman
PORTA_RICERCA = 48899        # qui rispondono con indirizzo, MAC e numero di serie
DOMANDA = b"WIFIKIT-214028-READ"


class Assente(Exception):
    """L'inverter risponde, ma quei dati non li ha."""


def crc16(dati):
    crc = 0xFFFF
    for byte in dati:
        crc ^= byte
        for _ in range(8):
            crc = (crc >> 1) ^ 0xA001 if crc & 1 else crc >> 1
    return crc


def lettura(inizio, quanti):
    """La richiesta Modbus: funzione 3, cioe solo lettura."""
    corpo = struct.pack(">BBHH", 1, 3, inizio, quanti)
    return corpo + struct.pack("<H", crc16(corpo))


def busta(serie, numero, modbus):
    """La richiesta Modbus dentro la busta "Solarman V5" che la chiavetta si aspetta."""
    frame = (b"\xa5" + struct.pack("<H", 15 + len(modbus)) + b"\x10\x45"
             + struct.pack("<H", numero) + struct.pack("<I", serie)
             + b"\x02" + bytes(14) + modbus)
    return frame + bytes((sum(frame[1:]) & 255, 0x15))


def valori(risposta, quanti):
    """Controlla la risposta Modbus e ne tira fuori i numeri."""
    if len(risposta) >= 5 and risposta[1] & 0x80 and crc16(risposta[:3]) == int.from_bytes(risposta[3:5], "little"):
        raise Assente(f"l'inverter non ha questi dati (codice {risposta[2]})")
    lungo = 5 + 2 * quanti
    risposta = risposta[:lungo]           # alcune chiavette aggiungono due zeri in fondo
    if (len(risposta) != lungo or risposta[:3] != bytes((1, 3, 2 * quanti))
            or crc16(risposta[:-2]) != int.from_bytes(risposta[-2:], "little")):
        raise ValueError("risposta non valida")
    return struct.unpack(f">{quanti}H", risposta[3:-2])


def ricevi(presa, n):
    dati = b""
    while len(dati) < n:
        pezzo = presa.recv(n - len(dati))
        if not pezzo:
            raise ConnectionError("la chiavetta ha chiuso il collegamento")
        dati += pezzo
    return dati


class Chiavetta:
    def __init__(self, ip, serie, porta=PORTA, attesa=5):
        self.ip, self.serie, self.porta, self.attesa = ip, serie, porta, attesa
        self.numero, self.diretta, self.presa = int(time.time()) % 200, False, None

    def chiudi(self):
        if self.presa:
            self.presa.close()
        self.presa = None

    def collega(self):
        if not self.presa:
            self.presa = socket.create_connection((self.ip, self.porta), self.attesa)
            self.presa.settimeout(self.attesa)

    def una_volta(self, inizio, quanti):
        self.collega()
        if self.diretta:                  # alcune chiavette vogliono il Modbus senza busta
            self.presa.sendall(lettura(inizio, quanti))
            testa = ricevi(self.presa, 3)
            resto = 2 if testa[1] & 0x80 else testa[2] + 2
            return valori(testa + ricevi(self.presa, resto), quanti)
        self.numero = (self.numero + 1) % 256
        self.presa.sendall(busta(self.serie, self.numero, lettura(inizio, quanti)))
        fine = time.time() + self.attesa
        while time.time() < fine:
            testa = ricevi(self.presa, 3)
            lungo = int.from_bytes(testa[1:3], "little")
            if testa[0] != 0xA5 or lungo > 2048:
                raise ValueError("risposta in un formato sconosciuto")
            frame = testa + ricevi(self.presa, lungo + 10)
            if frame[3:5] != b"\x10\x15" or frame[5] != self.numero:
                continue                  # messaggi di servizio della chiavetta
            vero = int.from_bytes(frame[7:11], "little")
            if vero != self.serie:        # la chiavetta dice il suo numero di serie
                self.serie = vero
            modbus = frame[25:-2]
            if len(modbus) < 5:
                raise ValueError("la chiavetta non ha avuto risposta dall'inverter")
            return valori(modbus, quanti)
        raise TimeoutError("nessuna risposta")

    def leggi(self, inizio, quanti, tentativi=3):
        for giro in range(tentativi):
            try:
                return {inizio + i: v for i, v in enumerate(self.una_volta(inizio, quanti))}
            except (OSError, ValueError):
                self.chiudi()
                if giro == tentativi - 1:
                    raise
                time.sleep(1)


def mio_indirizzo():
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
        try:
            s.connect(("192.0.2.1", 9))     # non manda niente: serve solo a sapere quale rete si usa
            return s.getsockname()[0]
        except OSError:
            return ""


def cerca_a_voce(destinazioni, attesa=3.0, porta=PORTA_RICERCA):
    """Chiede in rete "chi c'e?": le chiavette rispondono "indirizzo,MAC,numero di serie"."""
    trovate = {}
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
        s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        s.settimeout(0.3)
        fine, prossima = time.time() + attesa, 0
        while time.time() < fine:
            if time.time() >= prossima:
                prossima = time.time() + 1
                for d in destinazioni:
                    try:
                        s.sendto(DOMANDA, (d, porta))
                    except OSError:
                        pass
            try:
                dati, (da, _) = s.recvfrom(200)
            except OSError:
                continue
            campi = dati.decode("ascii", "ignore").strip("\x00\r\n ").split(",")
            if len(campi) == 3 and campi[2].strip().isdigit() and re.fullmatch(r"[0-9A-Fa-f:]{12,17}", campi[1].strip()):
                trovate[da] = int(campi[2])
    return trovate


def cerca_porta(rete, porta=PORTA):
    """Bussa alla porta delle chiavette su tutti gli indirizzi di casa."""
    def prova(n):
        ip = f"{rete}.{n}"
        try:
            socket.create_connection((ip, porta), 0.8).close()
            return ip
        except OSError:
            return None
    with concurrent.futures.ThreadPoolExecutor(64) as gruppo:
        return [ip for ip in gruppo.map(prova, range(1, 255)) if ip]


# ---------------------------------------------------------------- i due modi di leggere
def segno(v):
    return v - 65536 if v >= 32768 else v


def doppio(r, a, scala):
    if a not in r or a + 1 not in r:
        return None
    v = r[a] << 16 | r[a + 1]
    return None if v == 0xFFFFFFFF else v * scala


NUOVI = ((0x0404, 13), (0x0418, 4), (0x0484, 12), (0x04AF, 1), (0x0584, 6),
         (0x0604, 7), (0x0667, 3), (0x0684, 24))       # ibridi HYD ZP1, ZSS HP e simili
VECCHI = ((0x0200, 42),)                               # ibridi HYD ES


def leggi_tutto(chiavetta, finestre):
    registri, mancanti = {}, []
    for inizio, quanti in finestre:
        try:
            registri.update(chiavetta.leggi(inizio, quanti))
        except (OSError, ValueError, Assente) as errore:
            mancanti.append(f"{inizio:04X}: {errore}")
    return registri, mancanti


def capisci(chiavetta):
    """Prova il modo dei modelli recenti e poi quello vecchio: vale quello con una tensione di rete credibile."""
    problemi = []
    for nome, finestre, prova in (("nuovo", NUOVI, 0x048D), ("vecchio", VECCHI, 0x0206)):
        for diretta in (False, True):
            chiavetta.diretta = diretta
            chiavetta.chiudi()
            try:
                inizio = next((a, n) for a, n in finestre if a <= prova < a + n)
                r = chiavetta.leggi(*inizio, tentativi=2)
            except (OSError, ValueError, Assente) as errore:
                problemi.append(f"modo {nome}{' diretto' if diretta else ''}: {errore}")
                continue
            if not 1500 <= r[prova] <= 2900:       # 150-290 V
                problemi.append(f"modo {nome}: tensione di rete {r[prova] / 10} V, non credibile")
                continue
            registri, mancanti = leggi_tutto(chiavetta, finestre)
            registri.update({k: v for k, v in r.items() if k not in registri})
            return nome, registri, mancanti
    return None, {}, problemi


def misure(nome, r):
    """Dai numeri grezzi alle grandezze: potenze in W, energie in kWh."""
    def n(a, scala=1.0, con_segno=False):
        return None if a not in r else (segno(r[a]) if con_segno else r[a]) * scala
    if nome == "nuovo":
        pv = [n(0x0586, 10), n(0x0589, 10)]
        percento = r.get(0x0668, 0) or r.get(0x0608)
        return {
            "stato": {0: "in attesa", 1: "si sta controllando", 2: "funziona", 3: "in emergenza (senza rete)",
                      4: "GUASTO", 5: "GUASTO permanente"}.get(r.get(0x0404), "sconosciuto"),
            "pv": None if None in pv else sum(pv), "stringhe": [(pv[0], n(0x0584, .1)), (pv[1], n(0x0587, .1))],
            "percento": percento if percento is not None and percento <= 100 else None,
            "carica": n(0x0606, 10, True), "temp": n(0x0607, 1, True), "salute": n(0x0609), "cicli": n(0x060A),
            "casa": n(0x04AF, 10, True), "immette": n(0x0488, 10, True), "volt": n(0x048D, .1),
            "oggi": [doppio(r, a, .01) for a in (0x0684, 0x0688, 0x068C, 0x0690, 0x0694, 0x0698)],
            "totali": [doppio(r, a, .1) for a in (0x0686, 0x068A, 0x068E, 0x0692, 0x0696, 0x069A)],
        }
    return {
        "stato": {0: "in attesa", 1: "si sta controllando", 2: "funziona", 3: "carica la batteria", 4: "usa la batteria",
                  5: "in emergenza (senza rete)", 6: "GUASTO", 7: "GUASTO permanente"}.get(r.get(0x0200), "sconosciuto"),
        "pv": n(0x0215, 10), "stringhe": [],
        "percento": r.get(0x0210), "carica": n(0x020D, 10, True), "temp": n(0x0211, 1, True), "salute": None, "cicli": None,
        "casa": n(0x0213, 10), "immette": n(0x0212, 10, True), "volt": n(0x0206, .1),
        "oggi": [n(a, .01) for a in (0x0218, 0x021B, 0x021A, 0x0219, 0x0224, 0x0225)],
        "totali": [doppio(r, a, 1) for a in (0x021C, 0x0222, 0x0220, 0x021E, 0x0226, 0x0228)],
    }


def watt(v):
    return "?" if v is None else f"{v:.0f} W"


def verso(v, su, giu):
    if v is None:
        return "?"
    return "ferma" if abs(v) < 10 and su.startswith("si") else f"{su if v >= 0 else giu} {abs(v):.0f} W"


def racconta(m):
    righe = [f"INVERTER    {m['stato']}", ""]
    stringhe = "   ".join(f"stringa {i}: {p:.0f} W a {v:.0f} V" for i, (p, v) in enumerate(m["stringhe"], 1)
                          if p is not None and v is not None)
    righe.append(f"Pannelli    {watt(m['pv'])}" + (f"   ({stringhe})" if stringhe else ""))
    batteria = "?" if m["percento"] is None else f"{m['percento']} %"
    righe.append(f"Batteria    {batteria}   {verso(m['carica'], 'si sta caricando con', 'sta dando')}")
    extra = [f"{m['temp']:.0f} gradi" if m["temp"] is not None else "",
             f"salute {m['salute']:.0f} %" if m["salute"] is not None else "",
             f"{m['cicli']:.0f} cicli" if m["cicli"] is not None else ""]
    if any(extra):
        righe.append("            " + ", ".join(x for x in extra if x))
    righe.append(f"Casa        {watt(m['casa'])}")
    rete = verso(m["immette"], "immette", "preleva")
    righe.append(f"Rete        {rete}" + (f"   ({m['volt']:.0f} V)" if m["volt"] is not None else ""))
    nomi = ("pannelli", "casa", "presi", "immessi", "caricati", "scaricati")
    for titolo, serie in (("Oggi", m["oggi"]), ("Da sempre", m["totali"])):
        righe += ["", f"{titolo} (kWh)"]
        voci = [f"{n} {'?' if v is None else f'{v:.1f}'}" for n, v in zip(nomi, serie)]
        righe += ["   " + "   ".join(voci[:3]), "   " + "   ".join(voci[3:])]
    return "\n".join(righe)


def main(argomenti):
    serie = next((int(a) for a in argomenti if a.isdigit()), 0)
    dato_ip = next((a for a in argomenti if a.count(".") == 3), "")
    mio = mio_indirizzo()
    rete = mio.rsplit(".", 1)[0]
    print("Cerco la chiavetta WiFi dell'inverter (solo lettura, non cambio niente)...", flush=True)
    if dato_ip:
        candidate = {dato_ip: serie}
    else:
        candidate = cerca_a_voce(["255.255.255.255"] + ([rete + ".255"] if mio else []))
        if not candidate and mio:
            print("Nessuna risposta alla chiamata: provo tutti gli indirizzi di casa...", flush=True)
            candidate = {ip: 0 for ip in cerca_porta(rete) if ip != mio}
    if not candidate:
        print("\nNON HO TROVATO nessuna chiavetta.\n"
              "Controlla che sia accesa e sulla stessa rete di Raptor Hub; poi cercala nel router e scrivi:\n"
              "   python3 cerca-inverter.py NUMERO_DI_SERIE INDIRIZZO_IP")
        return 1
    riuscito = 0
    for ip, trovata in candidate.items():
        chiavetta = Chiavetta(ip, serie or trovata)
        print(f"\nCHIAVETTA   {ip}" + (f"   numero di serie {chiavetta.serie}" if chiavetta.serie else ""), flush=True)
        nome, registri, problemi = capisci(chiavetta)
        chiavetta.chiudi()
        if not nome:
            print("Non sono riuscito a leggere l'inverter da qui:")
            for p in problemi:
                print("  -", p)
            if not chiavetta.serie:
                print("Riprova scrivendo il numero di serie stampato sulla chiavetta:\n"
                      f"   python3 cerca-inverter.py NUMERO_DI_SERIE {ip}")
            continue
        riuscito += 1
        print(f"(letto nel modo {nome}; numero di serie {chiavetta.serie})\n")
        print(racconta(misure(nome, registri)))
        if problemi:
            print("\nDati non letti:", "; ".join(problemi))
        with open("inverter.txt", "w") as f:
            f.write(f"modo {nome}\n" + " ".join(f"{a:04X}={v}" for a, v in sorted(registri.items())) + "\n")
    if riuscito:
        print("\nOra apri l'app Zucchetti, confronta i numeri e manda una foto di tutte e due le schermate.")
    return 0 if riuscito else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
