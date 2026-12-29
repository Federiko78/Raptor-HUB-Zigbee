#!/usr/bin/env python3
"""Casa: pannello web locale per dispositivi Tuya Wi-Fi e Zigbee.

Va messo nella stessa cartella di devices.json (creato da "python -m tinytuya wizard").
Avvio:  python casa.py   ->   http://IP_DELLA_RASPBERRY:60000
"""
import array
import ast
import asyncio
import base64
import calendar
import concurrent.futures
import contextlib
import csv
import datetime
import hashlib
import functools
import hmac
import html
import io
import ipaddress
import math
import json
import zipfile
import wave
import os
import queue
import re
import secrets
import shlex
import shutil
import signal
import smtplib
import sqlite3
import ssl
import subprocess
import sys
import socket
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from email.message import EmailMessage
from pathlib import Path

# ---------------------------------------------------------------- schermo HDMI touch
# Sul monitor va il pannello vero (indirizzo /schermo) in un browser a tutto schermo: "cage" + Chromium, senza desktop.
# "casahub.py --schermo" lo avvia; --installa-schermo prepara la Raspberry una volta sola.

SERVIZIO_SCHERMO = Path("/etc/systemd/system/casahub-schermo.service")
PAM_SCHERMO = Path("/etc/pam.d/casahub-schermo")
REGOLE_BROWSER = Path("/etc/chromium/policies/managed/casahub.json")


def servizio_aggiornato():
    """Falso se sul sistema c'e il servizio di una versione vecchia: va rifatto il comando."""
    try:
        return "PAMName=casahub-schermo" in SERVIZIO_SCHERMO.read_text(encoding="utf-8")
    except OSError:
        return False


GRANDEZZE_SCHERMO = ("auto", "1", "1.25", "1.5", "1.75", "2")


def chiudi_schermo(serve):
    """Chiude il browser dello schermo (quando "serve" lo dice): il servizio lo riapre da solo dopo pochi secondi."""
    for f in Path("/proc").glob("[0-9]*/cmdline"):
        try:
            riga = f.read_bytes()
            if b".casahub-schermo" in riga and serve(riga):
                os.kill(int(f.parent.name), signal.SIGTERM)
        except OSError:
            pass


def chiudi_schermo_vecchio():
    """Dopo un aggiornamento chiude lo schermo aperto da una versione vecchia: il servizio lo riapre come si deve."""
    # 0.2.9: browser ingrandito; fino alla 0.2.12: freccia al centro e niente emoji
    # fino alla 0.2.26: niente scelta dell'uscita video e niente audio
    chiudi_schermo(lambda riga: b"--force-device-scale-factor" in riga
                   or riga.startswith(b"/usr/bin/cage") and (b"--casahub-freccia" not in riga or b"--uscita" not in riga))


def riavvia_schermo():
    chiudi_schermo(lambda riga: riga.startswith(b"/usr/bin/cage"))


def scelte_file(programma):
    try:
        x = json.loads((programma.parent / "schermo.json").read_text(encoding="utf-8"))
        return x if isinstance(x, dict) else {}
    except (OSError, ValueError):
        return {}


def mouse_scelto(programma):
    x = scelte_file(programma)
    uscita = (x.get("uscite") or {}).get(x.get("uscita", "hdmi")) or {}
    return uscita.get("mouse", x.get("mouse", True)) is not False


# ---- audio: i suoni dei tasti escono dalla presa cuffie della Raspberry o dal monitor HDMI
SCHEDE_AUDIO = {"jack": "Headphones", "hdmi": "vc4hdmi"}


def scheda_audio(quale, elenco="/proc/asound/cards"):
    """Il nome per il browser della presa scelta; vuoto se la Raspberry non ce l'ha."""
    try:
        righe = Path(elenco).read_text(errors="replace")
    except OSError:
        return ""
    trovata = re.search(r"\[\s*(" + SCHEDE_AUDIO.get(quale, "Headphones") + r"[A-Za-z0-9_]*)\s*\]", righe)
    return f"default:CARD={trovata[1]}" if trovata else ""


# ---- uscita video: un monitor alla volta, HDMI oppure DSI
CONFIG_AVVIO = Path("/boot/firmware/config.txt")
REGOLE_DSI = Path("/etc/udev/rules.d/90-casahub-dsi.rules")
OVERLAY_DSI = "vc4-kms-dsi-waveshare-panel-v2"
CARTELLA_LUCE = Path("/sys/class/backlight")
TESTO_REGOLE_DSI = (
    "# Raptor Hub: il tocco del monitor DSI segue il monitor anche quando e girato, e la luminosita si puo regolare\n"
    'SUBSYSTEM=="input", KERNEL=="event*", ATTRS{name}=="*Goodix*", ENV{WL_OUTPUT}="DSI-1"\n'
    'SUBSYSTEM=="input", KERNEL=="event*", ATTRS{name}=="*ft5x06*", ENV{WL_OUTPUT}="DSI-1"\n'
    'SUBSYSTEM=="backlight", ACTION=="add", RUN+="/bin/chgrp video /sys%p/brightness", RUN+="/bin/chmod g+w /sys%p/brightness"\n')


def senza_blocco_dsi(testo):
    return re.sub(r"(?ms)^# inizio Raptor Hub: monitor DSI$.*?^# fine Raptor Hub$\n?", "", testo)


def con_blocco_dsi(testo):
    """config.txt con il monitor DSI Waveshare 10,1 pollici acceso all'avvio."""
    testo = senza_blocco_dsi(testo)
    testo += "" if not testo or testo.endswith("\n") else "\n"
    video = "" if re.search(r"(?m)^dtoverlay=vc4-kms-v3d", testo) else "dtoverlay=vc4-kms-v3d\n"
    return testo + f"# inizio Raptor Hub: monitor DSI\n[all]\n{video}dtoverlay={OVERLAY_DSI},10_1_inch_a\n# fine Raptor Hub\n"


def dsi_preparato():
    try:
        testo = CONFIG_AVVIO.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False
    return bool(re.search(r"(?m)^dtoverlay=" + OVERLAY_DSI, testo)) and REGOLE_DSI.exists() and bool(shutil.which("wlr-randr"))


def imposta_luce(percento, cartella=None):
    """La retroilluminazione del monitor DSI. Falso se non c'e o non si puo toccare."""
    fatto = False
    for d in (cartella or CARTELLA_LUCE).glob("*"):
        try:
            massimo = int((d / "max_brightness").read_text())
            (d / "brightness").write_text(str(max(1, round(massimo * percento / 100))))
            fatto = True
        except (OSError, ValueError):
            pass
    return fatto


def comandi_uscita(nomi, scelte):
    """Per wlr-randr: resta acceso un solo monitor, quello scelto (o quello che c'e), girato come serve."""
    if not nomi:
        return []
    voluta = "DSI" if scelte.get("uscita") == "dsi" else "HDMI"
    tieni = next((n for n in nomi if n.startswith(voluta)), nomi[0])
    giro = 0
    if tieni.startswith("DSI"):          # il pannello DSI nasce in verticale
        dsi = (scelte.get("uscite") or {}).get("dsi") or {}
        giro = (90 if dsi.get("verso") == "orizzontale" else 0) + (180 if dsi.get("capovolto") else 0)
    spente = [x for n in nomi if n != tieni for x in ("--output", n, "--off")]
    return spente + ["--output", tieni, "--on", "--transform", str(giro) if giro else "normal"]


def prepara_uscita(programma):
    """Dentro "cage", prima del browser: accende il monitor scelto, lo gira e ne regola la luce."""
    scelte = scelte_file(programma)
    if scelte.get("uscita") == "dsi":
        imposta_luce(((scelte.get("uscite") or {}).get("dsi") or {}).get("luce", 80))
    attrezzo = shutil.which("wlr-randr")
    if not attrezzo:
        return
    for _ in range(10):
        elenco = subprocess.run([attrezzo], capture_output=True, text=True, timeout=20).stdout
        nomi = [riga.split()[0] for riga in elenco.splitlines() if riga[:1].strip()]
        if nomi:
            subprocess.run([attrezzo, *comandi_uscita(nomi, scelte)], timeout=20, check=False)
            return
        time.sleep(1)


def comando_browser(programma, modello):
    """Il comando che mette il pannello a tutto schermo."""
    opzioni = ["--ozone-platform=wayland", "--kiosk", "--noerrdialogs", "--disable-infobars", "--no-first-run",
               "--password-store=basic", "--hide-crash-restore-bubble", "--disable-features=Translate,PasswordLeakDetection", "--disable-pinch", "--overscroll-history-navigation=0",
               "--touch-events=enabled", "--check-for-update-interval=31536000", "--disk-cache-size=1048576",
               "--autoplay-policy=no-user-gesture-required",
               f"--user-data-dir={Path.home() / '.casahub-schermo'}"]
    scheda = scheda_audio(scelte_file(programma).get("audio", "jack"))
    if scheda:
        opzioni.append(f"--alsa-output-device={scheda}")
    if re.search(r"Pi (Zero|2|3)", modello):          # la scheda grafica delle Raspberry piccole non regge Chromium
        opzioni.append("--disable-gpu")
    browser = shutil.which("chromium") or shutil.which("chromium-browser") or "/usr/bin/chromium"
    # con il mouse abilitato il browser usa la freccia di sistema; disabilitato, eredita anche lui quella trasparente
    freccia = ["/usr/bin/env", "-u", "XCURSOR_PATH", "-u", "XCURSOR_THEME"] if mouse_scelto(programma) else []
    return ["/usr/bin/cage", "-s", "--", "/usr/bin/python3", str(programma), "--uscita", *freccia, browser, *opzioni, "--casahub-freccia", "http://127.0.0.1:60000/schermo"]


# Raspberry Pi OS Lite non ha il font delle emoji: sul monitor si vedrebbero dei quadratini.
# Qui dentro solo quelle che il pannello usa, prese da "Noto Color Emoji" (Copyright 2022 Google Inc., SIL Open Font License 1.1).
EMOJI_FONT = """
AAEAAAANAIAAAwBQQ0JEVNQ5gw4AAAigAABvAkNCTEM5QebmAAB3pAAAAJBHU1VCRHZMdQAAeDQAAAAgT1MvMpn2Z9cAAAGAAAAAYGNtYXC8S17nAAAB4A
AAARVoZWFkGkUgYwAAAPwAAAA2aGhlYRFkCAQAAAFcAAAAJGhtdHgJ9gAAAAABNAAAACZtYXhwAFYAOQAAANwAAAAgbmFtZXqbqjIAAAL4AAAFiHBvc3T7
JwCEAAAIgAAAACB2aGVhDl4EygAAeHwAAAAkdm10eAnEAAAAAHhUAAAAJgABAAAAEgAIAAIAAAAAAAIAAAABAAEAAABAAC4AAAAAAAEAAAACDAjmpqtBXw
889QALCAAAAAAAzcLUawAAAADja/V7AAD+DAn2B2wAAAAIAAIAAAAAAAAJ9gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEAAAds
/gwAAAn2AAAAAAn2AAEAAAAAAAAAAAAAAAAAAAABAAQJ9gGQAAUAAAUzBZkAAAEeBTMFmQAAA9cAZgISAAACAAYJAAAAAAAAAAAAAAAAAAAAAAAAAAAAAE
dPT0cAQCPz//8HbP4MAAAHbAH0AAAAAQAAAAAAAAdsAAAAIAABAAAAAgAAAAUAAAAUAAMACgAAAEUADgAAADEAAAABAP4PAAAAFQAAAAAAAAAGACPzAAAm
oAEB8yEAAfPgAAH1UgAB9uEAAAwAAAAAANAAAAAAAAAAEAAAI/MAACPzAAAAAQAAJqAAACahAAAAAgAAJwUAACcFAAAABAAB8xAAAfMQAAAABQAB8yEAAf
MhAAAABgAB8+AAAfPgAAAABwAB9KEAAfShAAAACAAB9OEAAfThAAAACQAB9PYAAfT2AAAACgAB9QwAAfUMAAAACwAB9SUAAfUlAAAADAAB9VIAAfVSAAAA
DQAB9qgAAfaoAAAADgAB9qoAAfaqAAAADwAB9rYAAfa2AAAAEAAB9uEAAfbhAAAAEQAAAAAAAA8AugADAAEECQAAADQAAAADAAEECQABACAANAADAAEECQ
ACAA4AVAADAAEECQADACAANAADAAEECQAEACAANAADAAEECQAFAJ4AYgADAAEECQAGABwBAAADAAEECQAHAEQBHAADAAEECQAIABgBYAADAAEECQAJABgB
YAADAAEECQAKAE4BeAADAAEECQALAD4BxgADAAEECQAMAD4BxgADAAEECQANApYCBAADAAEECQAOADQEmgBDAG8AcAB5AHIAaQBnAGgAdAAgADIAMAAyAD
IAIABHAG8AbwBnAGwAZQAgAEkAbgBjAC4ATgBvAHQAbwAgAEMAbwBsAG8AcgAgAEUAbQBvAGoAaQBSAGUAZwB1AGwAYQByAFYAZQByAHMAaQBvAG4AIAAy
AC4AMAA0ADcAOwBHAE8ATwBHADsAbgBvAHQAbwAtAGUAbQBvAGoAaQA6ADIAMAAyADQAMAA4ADIANwA6ADYAYwAyADEAMQA4ADIAMQBiADgANAA0ADIAYQ
BiADMANgA4ADMAYQA1ADAAMgBmADkAYQA3ADkAYgAyADAAMwA0ADIAOQAzAGYAYwBlAGQATgBvAHQAbwBDAG8AbABvAHIARQBtAG8AagBpAE4AbwB0AG8A
IABpAHMAIABhACAAdAByAGEAZABlAG0AYQByAGsAIABvAGYAIABHAG8AbwBnAGwAZQAgAEkAbgBjAC4ARwBvAG8AZwBsAGUALAAgAEkAbgBjAC4AQwBvAG
wAbwByACAAZQBtAG8AagBpACAAZgBvAG4AdAAgAHUAcwBpAG4AZwAgAEMAQgBEAFQAIABnAGwAeQBwAGgAIABkAGEAdABhAC4AaAB0AHQAcAA6AC8ALwB3
AHcAdwAuAGcAbwBvAGcAbABlAC4AYwBvAG0ALwBnAGUAdAAvAG4AbwB0AG8ALwBUAGgAaQBzACAARgBvAG4AdAAgAFMAbwBmAHQAdwBhAHIAZQAgAGkAcw
AgAGwAaQBjAGUAbgBzAGUAZAAgAHUAbgBkAGUAcgAgAHQAaABlACAAUwBJAEwAIABPAHAAZQBuACAARgBvAG4AdAAgAEwAaQBjAGUAbgBzAGUALAAgAFYA
ZQByAHMAaQBvAG4AIAAxAC4AMQAuACAAVABoAGkAcwAgAEYAbwBuAHQAIABTAG8AZgB0AHcAYQByAGUAIABpAHMAIABkAGkAcwB0AHIAaQBiAHUAdABlAG
QAIABvAG4AIABhAG4AIAAiAEEAUwAgAEkAUwAiACAAQgBBAFMASQBTACwAIABXAEkAVABIAE8AVQBUACAAVwBBAFIAUgBBAE4AVABJAEUAUwAgAE8AUgAg
AEMATwBOAEQASQBUAEkATwBOAFMAIABPAEYAIABBAE4AWQAgAEsASQBOAEQALAAgAGUAaQB0AGgAZQByACAAZQB4AHAAcgBlAHMAcwAgAG8AcgAgAGkAbQ
BwAGwAaQBlAGQALgAgAFMAZQBlACAAdABoAGUAIABTAEkATAAgAE8AcABlAG4AIABGAG8AbgB0ACAATABpAGMAZQBuAHMAZQAgAGYAbwByACAAdABoAGUA
IABzAHAAZQBjAGkAZgBpAGMAIABsAGEAbgBnAHUAYQBnAGUALAAgAHAAZQByAG0AaQBzAHMAaQBvAG4AcwAgAGEAbgBkACAAbABpAG0AaQB0AGEAdABpAG
8AbgBzACAAZwBvAHYAZQByAG4AaQBuAGcAIAB5AG8AdQByACAAdQBzAGUAIABvAGYAIAB0AGgAaQBzACAARgBvAG4AdAAgAFMAbwBmAHQAdwBhAHIAZQAu
AGgAdAB0AHAAOgAvAC8AcwBjAHIAaQBwAHQAcwAuAHMAaQBsAC4AbwByAGcALwBPAEYATAADAAAAAAAA+yQAgwAAAAEAAAAAAAAAAAAAAAAAAAAAAAMAAI
CIAGWIAAAH8YlQTkcNChoKAAAADUlIRFIAAACIAAAAgAgDAAAA5zfRDQAAATJQTFRFR3BMsXJHzIVSzIVSzIVSzIVSzIVSzIVSzIVSzIVSzIVSi1c4vXpM
i1c4m2M/s3NIpWlCkFs7rG5Fi1c4i1c4i1c4i1c4i1c4i1c4d2xyf2RbU5LZU5LZYoKvcHOEYabjgdT6gdT6c8HxaLDoXaHhgdT6gdT6gdT6nMe5rsGRvL
hrzrBB3agd4qYQgdT6jNj6mdz7m9LP8bkhq9K3gdT6sOX81fH9vuf2/8oogdT6puH7+sMj6rAW5s1TgdT6i9Ppyc6CgdT6zu/95qwUgdT678tD3Ovkwc+P
6ObD89uf+coy5shZ185sgdT6/OOc/+qpgdT6gdT62Nqf/9pmudCdisvnkMXZlMDQqsOuzsZ3vMSRobKzsKORq6mexoxht5uBw8SHvZV1tnZJi1c4i1c4i1
c4lwjJewAAAGZ0Uk5TACBEcICPv+//EKS//////////58Qj3DPUOH1otji7JyPv8bM0oN3ZM7Y4u/7/zDDycr/0RjT5dr/s87//+9Uw98k4v+n9uzd8v/8
/+ZE//8Mm+f/19ju//////////////+/54A6Da0DrgAABghJREFUeAHszkWCxSAURFHiBsTdZf9r7Gq3r/CGOVOkLjudSBmmadm244LnX+S54Ni2ZZoGox
dgP8T2dVeqQhQFVA02CnSgx9atCSzXJ+JagXqG45NyVFNCn1jI1LjUIS5TE3HaDh6phggZ02XEUqiHgEw4123gPJECtEJepTLJOFdLyBKZCiAJ+SQRlMX8
XhMuxBkCpPhEFHJFKv9JxXXUIerUQ3JBLGdqilKQKgumyqhqQaSukKGjaNouFVrSrm1Qoa0fhmGcpq4TT+u6aRrHYegZhXn4Mo4omtoOrm5DO2EfAV9mRm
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
s1vV0HOdglDyFhCyaJyBQc0fUoPXgvfjfdko02nXbKA6lJwC16kuiFELaLwFgiwaFAi8IV3j4u8tq5/CA8XoJ0cEyCOENN6CQBo0iDFyH6DDGbtTq3E0PK
RmQhrfeUKOllduIbOI0Tx948c9FfIXZ4jRGCo6nUFYLBDVGid2UogPpGWOX46Qr0mB/J0oCClECCkphAck7awhIC00yt3dXUwQV+qvt7e3dwmAKIbj9jWF
IImxaZDOOu121cg7q+Y/fFXa8H0MO7M++kPagAIZYCDNsJDBox+krdEgSEEU0oxqrVEFrDVfkwJppJAEQ8b6bDbTrXeKmj6bD4dz54saLBBtZJQxSp2ZpX
qz4bM0GS6CQqRVYF3P9tFcQyEqAdKbO6Umw9nEPlgEgFQWEi7POgpx7UdckNEztop9dsiehM8EgazFhswJNUh5VkeeVIs0YoDMiDVIjF+bqJBrGdIhOrkG
1sbJUyAjI3Kn869POp3OgfHXIQUibd5DIOSAGiokxwSRxEOYumsuAsh+UiB7/yvI5JCaSTSQn9TwgVQigOR5TGibQ/b2K4yLDfykK4/JP7/oOfSUyaHh9A
8vmQ8HDMlEkBSSXMghQyKB/GRICokDUvmATSYNz/wHsSFyaHeeDQwAAAAASUVORK5CYIKAiABliAAACE2JUE5HDQoaCgAAAA1JSERSAAAAiAAAAIAIAwAA
AOc30Q0AAAFBUExURUdwTP/WAP/WAP/WAP/WAP/WAP/WAP/WAP/WAP/WAP/WAP/WAP/dFf/fKf/ZC//mN//3b///jf/xWv/7gf/WAP/sSv/jLP/WAP/WAP
/WAP/WAP/wn//1v//rgP/yr//gQP/lYP/jUP/////bIP/87//63//3z//ocP/tj+bIW925gMKFJOezAPPEALJlAL1zA/nQBdGQAdSFAOy6ALdsA9qfAMR/
AOKsANOYI+6TAP+gAIKuwIKuwImutJmQbKZ9OYCtv4KuwJqolN6kM7ykYIKuwIKuwJKzqKC4kePNLMLDXrW/ctfKPoKuwEiImmCDkG+mt22hsmOcrlmUpl
uVp0SGlz6Cky94iTZ9ji94iU6PoHa2xoW6y5TR4DB5ijh+j4zF1S94iS94iTRreEJCQjxQVThdZkJCQkJCQkJCQkJCQkAImQUAAABrdFJOUwAQQICfv+//
j88g3///////////UP//YHAwr///////////////////////////////////////////LNr///+//////1nv////////k0gQ/////6r/////gP/////Pj/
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
xtURQ7SSNHrThoJW6a42N1xo5KcWAauB0l4DmIvBtL/OsOqTpodeslGTlwdCvFscDm5JfPPaZ+CceQt9ApgQMfQW1d7wg1R6Efc3Rqe0chr/0SJLeWbJSp
taiu/yLVB3Hj/P22K8vaVtI1B176JXI3F1eoknD0tWKpnOziA6OuVAcuzlKLAscwGlUY73FIFloUOAAZHFuxaN4KjuErR57/WDli4TLVMUwKSzuwKHCgZR
0os+1Ah6NtB0oC+w58IFp3YFHgsNwhJ6ItHFZzD+Le79M/VSVXDvPKuX0AAAAASUVORK5CYIKAiABliAAADJOJUE5HDQoaCgAAAA1JSERSAAAAiAAAAIAI
AwAAAOc30Q0AAAFlUExURUdwTPlTIvxoFfpaHPRDNvVFM/VDNfZJLvhQJfpXHfhQJvtbGPVFM/ZIL/xgFPdMKvdPJvhSI/pXHPlUH/pXHPpZGfpYG/tbF/
tbFvxhEftdFPtfEvxgEPxiDv1jDP5vB/1lCv1mCf5pCP5nB/5oBv5pBP94AP9rAv9yAP+2Nv/xdv+oIv5pBv9tAP+FAP/Wa//xef+TA/1jDv+jFP/mb/9v
AP9wAP++P/+HAP9qBf/LVf96AP90AP/FS/91AP+cDv93AP9/AP/RYv95AP+BAP97AP+KAP+DAP99AP+AAP+OAv+wKf+KAP+EAP/yff/yf//ygv/zhf+MAP
/zif+QAP/zjf/dfv/EXP/1m//0kf+YAP/1oP/lkP/0lv+WAP/2pP/ad//omf/2qP/3rP/hiP/vqP/3sP/3tP/4t//4u//4vv97AP/5wv/0tv+RAP/rof+T
AP/xr/+QAP+UAP+RAP+XAP+YACQVZX4AAAB3dFJOUwAgEHD/6seohGAwQP//UP///8b////f7/+f//////8w//++////////////7///////if///////9
r///////////9g//8g////////////////////////////////////////////////7///h/+m/8pI52jvzEuN/QAACmZJREFUeAHs0QVuxEAMhWEP0/KG
y/c/ZCm17GTFijylX2jhJz/479elNFSMMvY950NMGarmLOVNrgyhXFRQp+zsKl8qSSxVl2LsbV5BhYK9zSWQTzsCUKHyOJTXIJ7bsWpKzG5dJYna88jiQT
rPIYSxEYSLHEEWawvIdjhiK4vTIFo5LiNKrAShUKJkISfW0hJqQChGUSDY4XSeO1FIiSBYPC/ilL0DwS7ndYxyALH0lXXGkBJArHRdtXiLA7EuDQ8tSDkW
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
R2myJQwXO3G4KFvCuLVTx62yJQygO3UALVvCSL5TRvJ+l7hJAf7/VTMpUETDyrZByQgrIwvfK6ysPdQlsDI7UQ7AxP6FIe6BhSEOi+AjI4sgZxhWpkkqE1
jZSLnqYWWs5V6DldWYlcCF5mtfyUV2dP9OLjDoy9mBQWSBEAfAtSEOYi0Al8daCPoAXBr0IfoUSNGnHgYLtDBYj8cFWjyuBwYDMTDYI5QAyzTnbBlAzBY2
MVuCxwLB46eIYu/D6fu4/osXv2Iyt3QAIgadAAAAAElFTkSuQmCCgIgAZYgAAAoXiVBORw0KGgoAAAANSUhEUgAAAIgAAACACAMAAADnN9ENAAAA/FBMVE
VHcEz0Qzb0Qzb0Qzb1Qzb0Qzb0Qzb0Qzb0Qzb0Qzb0Qzb0Qzb1RTf1TD73TTr2SDj4Ujz3VUP6WD36XD/2XlL9hmz/1cr3a174em38YED8saX+w7b8Y0D6
jID8ZEH+uq39ZkH9qJj4lYn+aED+a0D/zL//bED8n4//bkD/dEn/lHP/flf/tZ//rpjqPTPxQTTcOTDUMy3NLizLKyntWDzlTjnbd3TSVVPWRDzRY2KWuM
ftd2+RtsXg4ODg4ODg4ODg4ODKMzLYp6fJOjra2tuCrsCwx9DVjo6CrsC9zdSCrsCNtMTL1NeCrsDburqCrsCfvsqCrsCCrsCCrsC8nmtJAAAAVHRSTlMA
MEB/pL/V/xdZj+//////////////////////////////////////////////////////////////UL8Qe+r/n/////9A/////4j//7//z/8jcOaZaw+1AA
AIdklEQVR4AezQtQEDMRAEQB3srbD/dp3bfoZIU8KkaXqAqJkDwR8BuJlKelwuHtwhvOQHJ2rwgKjPzCh4GPT+DfAU3LxSeFYr6UaVa3rnGnvtYwyuuu1E
uKp/WLXj5kR1LgzgM3Xd57aFJCQYBZDSAkJte9/v/+3ehHAA617ZSn7/1dlZnpFzTkKQsQA3+aqThTrlQvCFivXUt7iNRRHHbX66+NdSECkZbvvlZapjQa
SUAInxR75bhsQ7TJRSEoNY7xcax+8MOcyvlySJwiDVEWYCDJ48BPmNa7HOQHhuwNlrjRnOKclvfyUScMxofcSAFQZHL9MvmDDGOAb/+CoRzlmISarHeyBK
gw13TL9iJISYgjz6KhHOmBAYvWmdwhGVIWCEGX1RViQjIUCevI1Vk2M2uA5aU70mtSFhHKcPEUglZcQ9DlcMAhFJqfhYrVo3IayiNhSAsJmCBCpRNF4cfw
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
"""
# una freccia del mouse fatta di un solo punto trasparente (formato Xcursor)
FRECCIA_VUOTA = (b"Xcur" + (16).to_bytes(4, "little") + (0x10000).to_bytes(4, "little") + (1).to_bytes(4, "little")
                 + b"".join(n.to_bytes(4, "little") for n in (0xfffd0002, 24, 28, 36, 0xfffd0002, 24, 1, 1, 1, 0, 0, 0, 0)))


def prepara_utente_schermo(casa_utente):
    """Emoji e freccia trasparente nella cartella dell'utente dello schermo (non serve essere amministratori)."""
    font = casa_utente / ".local" / "share" / "fonts" / "casahub-emoji.ttf"
    dati = base64.b64decode(EMOJI_FONT)
    font.parent.mkdir(parents=True, exist_ok=True)
    if not font.exists() or font.read_bytes() != dati:
        font.write_bytes(dati)
    frecce = casa_utente / ".casahub-cursore"
    for tema in ("default", "casahub-vuoto"):
        cartella = frecce / tema / "cursors"
        cartella.mkdir(parents=True, exist_ok=True)
        for nome in ("default", "left_ptr", "arrow", "top_left_arrow"):
            (cartella / nome).write_bytes(FRECCIA_VUOTA)
    return frecce


def esegui_schermo():
    """Parte dal servizio: aspetta che Raptor Hub risponda e apre il browser."""
    programma = Path(__file__).resolve()
    if not os.environ.get("XDG_RUNTIME_DIR") or not os.path.exists("/usr/bin/cage"):
        nato = programma.stat().st_mtime               # servizio della 0.2.8: lo si dice sul monitor
        try:
            os.write(0, ("\033[2J\033[H\n  Raptor Hub ha una nuova grafica per lo schermo.\n\n  Rifai il comando di installazione:\n"
                         "  lo trovi nel pannello, in Impostazioni > Uscita video.\n").encode())
        except OSError:
            pass
        while programma.stat().st_mtime == nato:
            time.sleep(10)
        return
    for _ in range(60):
        try:
            urllib.request.urlopen("http://127.0.0.1:60000/api/schermo", timeout=5).close()
            break
        except OSError:
            time.sleep(3)
    try:
        modello = Path("/proc/device-tree/model").read_text(errors="replace")
    except OSError:
        modello = ""
    comando = comando_browser(programma, modello)
    try:
        # la freccia che "cage" tiene ferma al centro diventa invisibile; il browser usa la sua, solo quando muovi il mouse
        os.environ.update(XCURSOR_PATH=str(prepara_utente_schermo(Path.home())), XCURSOR_THEME="casahub-vuoto")
    except OSError as errore:
        print("Schermo: non ho potuto preparare emoji e freccia:", errore, flush=True)
    os.execv(comando[0], comando)


def unita_schermo(utente, programma):
    return f"""[Unit]
Description=Raptor Hub - schermo touch
After=casahub.service systemd-user-sessions.service plymouth-quit-wait.service dbus.socket systemd-logind.service
Wants=dbus.socket systemd-logind.service
Conflicts=getty@tty1.service

[Service]
Type=simple
User={utente}
PAMName=casahub-schermo
SupplementaryGroups=video render input audio
TTYPath=/dev/tty1
TTYReset=yes
TTYVHangup=yes
TTYVTDisallocate=yes
StandardInput=tty-fail
StandardOutput=journal
StandardError=journal
UtmpIdentifier=tty1
UtmpMode=user
Environment=WLR_LIBINPUT_NO_DEVICES=1
ExecStartPre=-+/bin/chvt 1
ExecStart=/usr/bin/python3 "{programma}" --schermo
Restart=always
RestartSec=5
# se la memoria finisce si sacrifica lo schermo, non il pannello
OOMScoreAdjust=500

[Install]
WantedBy=multi-user.target
"""


def accendi_al_primo_uso(programma):
    """Chi lancia l'installazione vuole vedere qualcosa: la prima volta lo schermo parte acceso."""
    scelte = programma.parent / "schermo.json"
    if scelte.exists():
        return
    scelte.write_text('{"attivo": true}', encoding="utf-8")
    proprietario = programma.stat()
    os.chown(scelte, proprietario.st_uid, proprietario.st_gid)     # poi lo riscrive Raptor Hub, che non e root


def uscita_scelta(programma, quale):
    """Dopo l'installazione col monitor DSI (o senza piu): quella diventa l'uscita in uso."""
    scelte = programma.parent / "schermo.json"
    x = scelte_file(programma)
    x.update(uscita=quale, attivo=True)
    scelte.write_text(json.dumps(x), encoding="utf-8")
    proprietario = programma.stat()
    os.chown(scelte, proprietario.st_uid, proprietario.st_gid)


def installa_schermo(togli=False, dsi=False, senza_dsi=False):
    """Una volta sola, con sudo: mette il browser e il servizio dello schermo."""
    import pwd
    if os.geteuid() != 0:
        raise SystemExit("Scrivi il comando con sudo davanti.")
    esegui = lambda *c, **k: subprocess.run(c, check=k.get("check", True))
    programma = Path(__file__).resolve()
    if dsi:
        if not (CONFIG_AVVIO.parent / "overlays" / (OVERLAY_DSI + ".dtbo")).exists():
            raise SystemExit("Nel sistema manca il file per questo monitor: scrivi  sudo apt update && sudo apt full-upgrade -y  poi riavvia e riprova.")
    if togli or senza_dsi:
        if CONFIG_AVVIO.exists():
            prima = CONFIG_AVVIO.read_text(encoding="utf-8", errors="surrogateescape")
            if senza_blocco_dsi(prima) != prima:
                CONFIG_AVVIO.write_text(senza_blocco_dsi(prima), encoding="utf-8", errors="surrogateescape")
        REGOLE_DSI.unlink(missing_ok=True)
    if togli:
        esegui("systemctl", "disable", "--now", "casahub-schermo", check=False)
        for f in (SERVIZIO_SCHERMO, PAM_SCHERMO, REGOLE_BROWSER):
            f.unlink(missing_ok=True)
        esegui("systemctl", "daemon-reload")
        esegui("systemctl", "enable", "--now", "getty@tty1", check=False)
        print("Schermo tolto: sul monitor è tornata la finestra di accesso di Linux.")
        return
    utente = pwd.getpwuid(programma.stat().st_uid).pw_name
    print("Installo il browser per lo schermo: serve internet e ci vogliono diversi minuti.", flush=True)
    esegui("apt-get", "update", check=False)
    esegui("apt-get", "install", "-y", "cage", "chromium", "fonts-dejavu-core", "wlr-randr")
    PAM_SCHERMO.write_text("auth required pam_unix.so nullok\naccount required pam_unix.so\n"
                           "session required pam_unix.so\nsession required pam_systemd.so\n", encoding="utf-8")
    REGOLE_BROWSER.parent.mkdir(parents=True, exist_ok=True)
    REGOLE_BROWSER.write_text('{"TranslateEnabled": false, "PasswordManagerEnabled": false}\n', encoding="utf-8")
    SERVIZIO_SCHERMO.write_text(unita_schermo(utente, programma), encoding="utf-8")
    accendi_al_primo_uso(programma)
    if dsi:
        copia = CONFIG_AVVIO.with_name("config.txt.casahub")
        prima = CONFIG_AVVIO.read_text(encoding="utf-8", errors="surrogateescape")
        if not copia.exists():
            copia.write_text(prima, encoding="utf-8", errors="surrogateescape")
        CONFIG_AVVIO.write_text(con_blocco_dsi(prima), encoding="utf-8", errors="surrogateescape")
        REGOLE_DSI.write_text(TESTO_REGOLE_DSI, encoding="utf-8")
        esegui("udevadm", "control", "--reload", check=False)
    if dsi or senza_dsi:
        uscita_scelta(programma, "dsi" if dsi else "hdmi")
    esegui("systemctl", "daemon-reload")
    esegui("systemctl", "disable", "--now", "getty@tty1", check=False)
    esegui("systemctl", "enable", "casahub-schermo")
    esegui("systemctl", "restart", "casahub-schermo")
    if dsi or senza_dsi:
        print("Fatto. Ora riavvia la Raspberry con:  sudo reboot  . Le scelte sono in Impostazioni > Uscita video.")
    else:
        print("Fatto: entro un minuto il monitor si accende. Le scelte sono in Impostazioni > Uscita video.")


if __name__ == "__main__" and len(sys.argv) > 1:
    if sys.argv[1] == "--schermo":
        esegui_schermo()
        sys.exit(0)
    if sys.argv[1] == "--uscita" and len(sys.argv) > 2:          # --uscita comando del browser...
        try:
            prepara_uscita(Path(__file__).resolve())
        except (OSError, subprocess.SubprocessError, ValueError) as errore:
            print("Schermo: uscita video non impostata:", errore, flush=True)
        os.execv(sys.argv[2], sys.argv[2:])
    if sys.argv[1] in ("--installa-schermo", "--togli-schermo"):
        installa_schermo(togli=sys.argv[1] == "--togli-schermo", dsi="--dsi" in sys.argv, senza_dsi="--senza-dsi" in sys.argv)
        sys.exit(0)

import tinytuya
import uvicorn
from fastapi import FastAPI, Header, HTTPException, Request
from fastapi.responses import HTMLResponse, JSONResponse, RedirectResponse, Response, FileResponse
from pydantic import BaseModel

PORTA = 60000
VERSIONE = "0.2.33"
# Cosa cambia in ogni versione (la piu nuova in cima): il pannello lo legge dal file nuovo, senza eseguirlo,
# e lo mostra prima di installare. Tipi: nuovo, migliorato, corretto.
NOVITA = [
    ("0.2.33", [
        ("nuovo", "Allarme: scegli come avvisa il telefono (vibrazione e suono forte, vibrazione e suoneria delle chiamate, solo vibrazione o solo suoneria) con sei suoni da ascoltare. Serve l'app 1.4."),
        ("migliorato", "Impostazioni allarme a tendina: sensori, luci e prese divisi per categoria, con «Tutti» e «Nessuno»."),
        ("nuovo", "In basso nello screensaver dell'app si legge la versione dell'app."),
    ]),
    ("0.2.32", [("nuovo", "Aspetto e screensaver, Stile termostato: otto grafiche nuove per le schede (Iride, Sfera liquida, Colonna di calore, Cifra gigante, La giornata, Righello, Quadrante, Minimal), oltre a quella di sempre"),
                ("nuovo", "Gli stili valgono per app, telefono, tablet e computer: comandi e orari sono gli stessi. Il monitor resta com'è"),
                ("nuovo", "La temperatura di ogni sensore viene ricordata per la giornata: la disegna lo stile La giornata")]),
    ("0.2.31", [("nuovo", "Notifiche, Allarme che suona: scegli come arriva. Solo Tailscale (dalla Raspberry all'app Raptor Hub), ntfy + Tailscale, oppure l'app ntfy come prima"),
                ("nuovo", "App Android 1.3: suona lei l'allarme, anche a schermo spento, con Silenzia e Apri per disinserire; non serve più l'app ntfy"),
                ("nuovo", "App Android 1.3: avvisa se per qualche minuto non riesce a ricevere gli allarmi")]),
    ("0.2.30", [("corretto", "Sul monitor e sull'app il click suona solo quando premi davvero un tasto: non più scorrendo le schede o toccando i gradi"),
                ("migliorato", "Spostando il pallino del termostato si sente uno scatto a ogni mezzo grado"),
                ("migliorato", "App Android: lo screensaver non si chiude più scorrendo il dito; per entrare si tiene premuto un secondo e mezzo"),
                ("corretto", "App in verticale: la rotellina scorre con la pagina e non copre più i tasti delle stanze"),
                ("nuovo", "App Android 1.2: icona con l'occhio del rapace, schermate in grafica Raptor Hub e impostazioni senza l'indirizzo")]),
    ("0.2.29", [("corretto", "Su telefono e tablet le scritte non escono più dai tasti: se non ci stanno si rimpiccioliscono"),
                ("corretto", "La rotellina non copre più Antigelo né gli altri riquadri"),
                ("corretto", "Con 5 o più stanze il telefono in verticale ne mostra una per riga, non più due strette")]),
    ("0.2.28", [("nuovo", "App Android Raptor Hub: la vista del monitor a tutto schermo su telefono e tablet, in verticale e in orizzontale, con il Wi-Fi di casa"),
                ("migliorato", "La vista del monitor si adatta agli schermi piccoli: tasti in basso con l'icona sopra la scritta e termostati più compatti")]),
    ("0.2.27", [("nuovo", "Monitor DSI: supportato il Waveshare 10,1 pollici, in verticale o in orizzontale, anche capovolto, con la luminosità"),
                ("nuovo", "Monitor: oltre a Termostato, Allarme ed Energia ci sono le schede Luci e Prese; l'ordine di partenza è Termostato, Allarme, Energia, Luci, Prese"),
                ("nuovo", "Suoni dei tasti sul monitor: dieci click fra cui scegliere, con volume e uscita, in Impostazioni > Audio"),
                ("nuovo", "Lo scorrimento col dito fra le schede si può scegliere: animato, senza animazione (ora di serie) o spento"),
                ("migliorato", "La pagina Schermo HDMI diventa Uscita video, con le schede HDMI e DSI"),
                ("migliorato", "In verticale lo screensaver mette le stanze due per riga"),
                ("corretto", "Sul monitor con il tema scuro, nelle schede gialle la scritta Acceso ora si legge")]),
    ("0.2.26", [("nuovo", "Zigbee: dai sensori di temperatura e umidità che la misurano, come l'Aqara WSDCGQ11LM, si legge anche la pressione"),
                ("corretto", "Sui sensori Aqara e Xiaomi non compare più «Aggiorna almeno ogni», un'impostazione che non accettano")]),
    ("0.2.25", [("nuovo", "Screensaver \"Orologio e termostati\": sulla stanza accesa dal monitor scorre il tempo che rimane, in minuti e secondi"),
                ("corretto", "I sensori di sola temperatura che dichiarano \"Umidità 100%\" non la mostrano più")]),
    ("0.2.24", [("nuovo", "Schermo HDMI: nuovo screensaver \"Orologio e termostati\", con l'orologio grande e fino a 6 stanze tutte in basso"),
                ("nuovo", "Toccando una stanza sullo screensaver la accendi (diventa arancione) e toccandola di nuovo la spegni"),
                ("nuovo", "In Aspetto e screensaver scegli le stanze, il loro ordine e cosa fa il tocco: Scalda, Scenario o Niente")]),
    ("0.2.23", [("nuovo", "Manutenzione: «Cerca aggiornamento» controlla direttamente su GitHub e installa da lì, senza copiare file")]),
    ("0.2.22", [("migliorato", "Il progetto si chiama Raptor Hub Zigbee; installazione da zero da GitHub")]),
    ("0.2.21", [("corretto", "\"Aggiornato … fa\" contava dall'ultimo riavvio e non dall'ultimo segnale vero del dispositivo Zigbee"),
                ("nuovo", "Valvole: dopo 6 ore di silenzio la scheda dice NON RISPONDE"),
                ("migliorato", "Zigbee2MQTT: Raptor Hub attiva l'ora dell'ultimo segnale (last_seen) e lo riavvia una volta")]),
    ("0.2.20", [("nuovo", "Pagina Valvole: ogni scheda dice da quanto tempo è aggiornata, come nel termostato")]),
    ("0.2.19", [("nuovo", "Automazioni: azione \"Imposta temperatura\", con i gradi e la scelta di termostati e valvole (per accendere e spegnere con un tasto)")]),
    ("0.2.18", [("nuovo", "Tasto senza fili Aqara WXKG12LM: in Sensori mostra le ultime tre pressioni con data e ora"),
                ("nuovo", "Automazioni: premuto una volta, due volte, tenuto premuto, scosso"),
                ("nuovo", "Registro: filtro Tasti"),
                ("corretto", "Sensore di vibrazione: è rosso solo per pochi secondi dopo il colpo, poi torna Fermo"),
                ("corretto", "Sensibilità: cursore a destra più sensibile, a sinistra meno"),
                ("corretto", "Sensibilità: istruzioni giuste (prima si sposta il cursore, poi si preme il tasto del sensore)")]),
    ("0.2.17", [("nuovo", "Sensori di vibrazione (Aqara DJT11LM): si vedono in Sensori con la data dell'ultima vibrazione"),
                ("nuovo", "Vibrazione, inclinazione e caduta fanno scattare l'allarme e le automazioni"),
                ("corretto", "Cursori di un'impostazione che il dispositivo non comunica: ora dicono \"non letto\" invece di sembrare al minimo")]),
    ("0.2.16", [("corretto", "Touchscreen: si cambia scheda come sul telefono. Dito verso sinistra va a quella che in basso sta a destra, e viceversa")]),
    ("0.2.15", [("nuovo", "Termostato: tasto «Rimuovi stanza», accanto ad «Aggiungi stanza», sopra le schede"),
                ("nuovo", "Termostato: scegli 3 o 4 schede per riga; quelle in più vanno sotto"),
                ("nuovo", "Touchscreen: con tante stanze scorri in su col dito per vedere le altre"),
                ("nuovo", "In Aspetto scegli 3 o 4 stanze per riga anche per il monitor"),
                ("corretto", "Una stanza rimossa non ricompare più come scheda del suo sensore")]),
    ("0.2.14", [("nuovo", "Touchscreen: tema scuro disegnato apposta per il monitor"),
                ("nuovo", "In Aspetto scegli il tema del monitor, separato da quello di telefono e computer"),
                ("migliorato", "Scorrendo col dito la pagina si muove insieme a te e la scheda vicina entra di fianco"),
                ("corretto", "Valvole: In apertura e In chiusura restano in arancione finché la valvola non conferma"),
                ("nuovo", "Screensaver: l'ordine delle temperature si sceglie trascinando le tre lineette"),
                ("corretto", "Touchscreen: lo stile del grafico si salva da solo, senza più l'avviso «Non salvato»"),
                ("corretto", "Energia: il grafico prende tutta la larghezza della finestra in ogni stile"),
                ("migliorato", "Valvole: schede nuove, quasi quadrate, con lo stato nel cerchio e solo l'ultimo comando inviato")]),
    ("0.2.13", [("nuovo", "Schermo HDMI: l'ordine di Termostato, Energia e Allarme si sceglie trascinando le tre lineette"),
                ("corretto", "Touchscreen: con il mouse disabilitato non resta più la freccia ferma al centro"),
                ("migliorato", "Se abiliti o disabiliti il mouse, lo schermo si riavvia da solo"),
                ("corretto", "Touchscreen: al posto dei quadratini si vedono la fiammella e le altre icone"),
                ("corretto", "Screensaver: le temperature stanno in riquadri, con il nome della stanza scritto per intero"),
                ("nuovo", "Per ogni temperatura puoi scrivere tu il nome da mostrare sullo screensaver"),
                ("corretto", "Screensaver: orologio, giorno e temperature restano fermi al loro posto"),
                ("nuovo", "Touchscreen: scorri col dito per cambiare scheda (verso destra la successiva, verso sinistra la precedente, a giro)")]),
    ("0.2.12", [("nuovo", "Backup e ripristino in Manutenzione: sulla Raspberry, su chiavetta USB, sul telefono o PC, o via email"),
                ("nuovo", "Il backup è protetto da una password scelta da te"),
                ("nuovo", "Schermo HDMI: il mouse si può disabilitare, così funziona solo il touch"),
                ("corretto", "Disinserendo l'allarme il telefono smette di suonare (serve l'app ntfy 1.26 o successiva)"),
                ("nuovo", "Dopo la Prova dell'allarme che suona, un tasto per fermare il telefono"),
                ("migliorato", "Manutenzione mostra solo le novità della versione installata"),
                ("migliorato", "Pagina Schermo HDMI riordinata in riquadri; la scelta sul PIN ora sta in Impostazioni allarme"),
                ("nuovo", "Touchscreen: la rotellina in alto a destra apre tutto il pannello, con la password e la tastiera a schermo"),
                ("nuovo", "Screensaver a scelta: nero, orologio, orologio con le temperature che vuoi, cornice di foto"),
                ("nuovo", "Le foto della cornice si caricano dal telefono o dal PC"),
                ("migliorato", "La pagina Aspetto diventa Aspetto e screensaver: lì si sceglie anche quando e come parte")]),
    ("0.2.11", [("nuovo", "Alba e tramonto: la Raspberry li calcola da sola, scegli la città in Impostazioni, Data e ora"),
                ("nuovo", "Automazioni all'alba o al tramonto, anche un po' prima o un po' dopo"),
                ("nuovo", "Negli Scenari un tasto per farli partire all'alba o al tramonto"),
                ("corretto", "Schermo HDMI: tolta la barra di scorrimento sul lato destro, anche sopra il salvaschermo")]),
    ("0.2.10", [("nuovo", "Sezione Fancoil nel menu, fra Prese e Valvole"),
                ("corretto", "Scrivendo il PIN dell'allarme il browser non propone più di salvare la password"),
                ("nuovo", "Salvaschermo: dopo un po' che nessuno tocca, orologio e giorno su sfondo scuro"),
                ("nuovo", "Dal touchscreen si sceglie Centralizzato o Per stanza, e si accende o spegne l'antigelo"),
                ("nuovo", "Dal touchscreen si impostano gli orari: ore da toccare in una griglia, gradi con meno e più"),
                ("migliorato", "Energia: Prodotto e consumato sta accanto alle schede; con due Shelly EM ognuno ha il suo, sotto le sue schede"),
                ("migliorato", "Grandezza Automatica sul monitor: viene rimessa da sola con l'aggiornamento"),
                ("migliorato", "Le schede del termostato e dell'energia si allargano quanto la finestra, con le manopole tutte alla stessa altezza"),
                ("migliorato", "La presa usata come sirena è grigia e non si comanda a mano: toccandola compare l'avviso"),
                ("migliorato", "Termostato: «+ Associa» è diventato un + in alto a destra, con lo stato al centro"),
                ("migliorato", "Tolto il tasto Guarda com'è"),
                ("corretto", "Sul monitor si vedeva solo la parte in alto a sinistra: ora la pagina occupa tutto lo schermo")]),
    ("0.2.9", [("nuovo", "Schermo touch: termostato, energia e allarme si comandano con il dito"),
               ("nuovo", "Tastierino per il PIN dell'allarme; senza PIN dallo schermo non si disinserisce"),
               ("migliorato", "Sul monitor c'è la stessa grafica del pannello, al posto delle viste A e B"),
               ("nuovo", "Grandezza di scritte e tasti regolabile; sui monitor grandi si ingrandisce da sola"),
               ("migliorato", "La pagina Schermo HDMI dice se il tocco è riconosciuto e permette di vedere l'anteprima")]),
    ("0.2.8", [("nuovo", "Uscita HDMI: su un monitor collegato alla Raspberry vedi termostato, energia e allarme"),
               ("nuovo", "Due viste a scelta: tutto insieme, oppure una cosa alla volta a caratteri grandi"),
               ("nuovo", "Voce Impostazioni > Schermo HDMI, con colori chiari o scuri e spegnimento notturno"),
               ("nuovo", "In Manutenzione resta lo storico delle novità, versione per versione")]),
    ("0.2.7", [("nuovo", "Nella pagina Valvole vedi se ogni valvola è aperta, chiusa o ancora in attesa, secondo quello che dice la testina"),
               ("corretto", "Se la testina non conferma, il comando viene ripetuto dopo 20 secondi invece che dopo 2 minuti"),
               ("nuovo", "Se Zigbee2MQTT non riesce a consegnare un comando, lo vedi nella scheda della valvola"),
               ("migliorato", "Una valvola assegnata a una stanza la comanda solo il termostato: Apri e Chiudi restano attivi per quelle libere"),
               ("migliorato", "Una testina sta in una stanza sola: se è già presa, non si può associare a un'altra")]),
    ("0.2.6", [
        ("nuovo", "Nella pagina Valvole vedi cosa viene inviato alla testina e cosa risponde"),
        ("corretto", "La testina riceve il comando anche quando il pannello la credeva già a posto"),
        ("corretto", "La testina lasciata in off o in boost viene rimessa in auto prima di comandarla"),
        ("nuovo", "Avviso in chiaro se la testina Eurotronic segnala un errore (E1, E2, E3)"),
        ("corretto", "Dopo Apri o Chiudi, il termostato riprende la valvola appena la stanza chiede o smette di chiedere caldo"),
    ]),
    ("0.2.5", [
        ("nuovo", "Sezione Valvole nel menu, come Luci e Prese"),
        ("nuovo", "Dal menu di un dispositivo puoi dire che è una valvola, anche se è una testina"),
        ("nuovo", "Apri e Chiudi per provare ogni valvola: le testine vanno a 30° e a 5°"),
    ]),
    ("0.2.4", [
        ("nuovo", "Prima di installare un aggiornamento vedi cosa cambia"),
    ]),
    ("0.2.3", [("corretto", "Pagina Energia: le schede non fanno più uscire le scritte"),
               ("migliorato", "Tabella più piccola e consumati, prodotti e differenza su una sola riga"),
               ("migliorato", "Grafico dell'energia con scritte e dimensioni più leggibili")]),
    ("0.2.2", [("nuovo", "Registro dell'allarme come in una centrale"),
               ("nuovo", "Registro giornaliero degli eventi, da scaricare o ricevere per email"),
               ("nuovo", "Tre stili per il grafico dell'energia, con la differenza fra prodotto e consumato"),
               ("migliorato", "Consumi in rosso e produzione in verde")]),
]
CARTELLA = Path(__file__).resolve().parent
FILE_DISPOSITIVI = CARTELLA / "devices.json"
FILE_IP = CARTELLA / "ip_cache.json"
FILE_STATI = CARTELLA / "stati.json"      # ultimo stato dei dispositivi Zigbee
FILE_AUTOMAZIONI = CARTELLA / "automazioni.json"
FILE_CLOUD = CARTELLA / "tinytuya.json"   # credenziali salvate dal wizard
FILE_ACCESSO = CARTELLA / "accesso.json"  # password del pannello (solo l'impronta)
FILE_PANNELLO = CARTELLA / "pannello.json"  # nome mostrato in alto
NOME_PREDEFINITO = "Raptor Hub Zigbee"
FILE_ORDINE = CARTELLA / "ordine.json"      # in che ordine mostrare le schede
FILE_STANZE = CARTELLA / "stanze.json"      # stanze (copia di quelle dell'app Tuya) e loro ordine
DURATA_PAIRING = 120
PROGRAMMA = Path(__file__).resolve()
SORGENTE = PROGRAMMA.read_bytes()          # il programma in esecuzione, anche se poi viene sovrascritto
CARTELLA_AGGIORNAMENTO = CARTELLA / "aggiornamento"   # qui si copia la versione nuova
FILE_MENU = CARTELLA / "menu.json"          # voci del menu nascoste su telefono e tablet
FILE_ASPETTO = CARTELLA / "aspetto.json"    # tema, forma delle schede e caratteri scelti
FILE_MOVIMENTI = CARTELLA / "movimenti.json"  # quando ogni sensore ha visto muoversi l'ultima volta
FILE_RIPOSO = CARTELLA / "riposo.json"      # per ogni sensore di movimento: dopo quanti secondi torna libero
FILE_CONFERMA = CARTELLA / "conferma.json"    # sensori di movimento che vogliono due rilevamenti
FILE_CADENZA = CARTELLA / "cadenza.json"    # ogni quanti minuti, almeno, deve farsi sentire un sensore
FILE_GENERI = CARTELLA / "generi.json"      # cosa e ogni dispositivo: "luce", "presa" o "valvola"
FILE_APERTURE = CARTELLA / "aperture.json"  # per ogni sensore: porta, finestra, cancello o basculante
TIPI_APERTURA = ("porta", "finestra", "cancello", "basculante")
SCELTE_ASPETTO = {**{f"icona_{t}": ("1", "2", "3", "4") for t in TIPI_APERTURA},
                  "tema": ("scuro", "chiaro"), "schede": ("tessere", "righe", "pannelli"),
                  "testo": ("medio", "normale", "grande"),
                  "ore": ("24", "12"),     # il primo e quello iniziale
                  "grafico": ("sopra", "colonne", "righe"),
                  "colonne": ("4", "3"),   # stanze del termostato per riga su computer (sul telefono sempre una)
                  # disegno delle schede del termostato: app, telefono e computer (il monitor resta con quello di sempre)
                  "termo": ("attuale", "iride", "sfera", "colonna", "cifra", "giornata", "righello", "quadrante", "minimal")}
FILE_STORICO_TEMP = CARTELLA / "temperature.json"   # le temperature di oggi, un punto ogni dieci minuti
PASSO_STORICO = 10         # minuti
FILE_TERMOSTATO = CARTELLA / "termostato.json"   # stanze, fasce orarie e rele del riscaldamento
MARGINE = 0.3              # gradi sotto l'obiettivo prima di riaccendere
SENSORE_MUTO = 3 * 3600    # secondi senza notizie dopo i quali il sensore non e piu affidabile
MODI = ("programma", "manuale")
TEMP_ANTIGELO = 7.0
TIPI_RELE = ("valvola", "fancoil", "rele")
# fasce settimanali: giorni 0=lunedi ... 6=domenica; "alle" non oltre "dalle" vuol dire il giorno dopo.
# Fuori dalle fasce vale "base"; dove due si sovrappongono vale quella iniziata per ultima.
FASCE_CASA = [{"giorni": [0, 1, 2, 3, 4, 5, 6], "dalle": d, "alle": a, "temp": t}
              for d, a, t in (("06:30", "09:00", 20), ("09:00", "17:00", 18), ("17:00", "23:00", 20))]

# "casa" e il comando centrale: in "centralizzato" vale per tutte le stanze
termostato = {"attivo": False, "caldaia": [], "zone": [], "comandati": [], "testine": [], "ritardo": 0,   # secondi
              "centralizzato": True, "antigelo": False, "gelo_sensore": "",
              "casa": {"modo": "programma", "manuale": 20, "base": 17, "fasce": FASCE_CASA},
              "nascosti": []}     # sensori di stanze rimosse: non si ripresentano come scheda
richiesta_caldaia = {"da": None}     # da quando c'e almeno una stanza fredda
chiedono = {}       # id stanza -> sta chiedendo caldo (per il programma o per l'antigelo)
normali = {}        # id stanza -> caldo chiesto da programma o manuale
gelo = {}           # id stanza -> l'antigelo sta scaldando
gelo_fuori = {"attivo": False}       # il sensore esterno sta tenendo accesa la caldaia
comando_dato = {}   # "id:dp" -> (valore, quando): per non ripetere il comando di continuo
PROVA_A_MANO = 600  # secondi in cui la scheda dice "comandata a mano"
a_mano = {}         # id -> (fino a quando, aperta)


def in_prova(ident):
    voce = a_mano.get(ident)
    return voce if voce and voce[0] > time.time() else None


FILE_SEGNALI = CARTELLA / "segnali.json"     # ultimo segnale misurato da ogni dispositivo
OGNI_SEGNALE = 6 * 3600                      # poche richieste: il piano di prova Tuya ha un limite
segnali = {}         # id dispositivo -> {"valore", "tipo" RSSI o LQI, "tacche", "ora"}
misura = {"in_corso": False, "messaggio": "", "numero": 0}
FILE_NTFY = CARTELLA / "ntfy.json"          # allarme che suona: acceso o no e nome segreto del canale
NTFY = "https://ntfy.sh/"
FILE_TELEGRAM = CARTELLA / "telegram.json"  # token del bot e chat a cui scrivere
DURATA_ATTESA_WIFI = 300                    # quanto aspettare il dispositivo aggiunto dall'app
CODICI_CONSUMO = {"cur_current", "cur_power", "cur_voltage", "phase_a", "total_forward_energy",
                  "forward_energy_total"}
OGNI_CONSUMI = 5                            # ogni quanti secondi richiedere i consumi
DOPO_COMANDO = (1, 2, 4, 6)                 # richieste ravvicinate dopo acceso/spento
DURATA_ACCESSO = 30 * 24 * 3600            # per quanto il browser resta collegato
REGIONI = {"eu": "Europa centrale", "eu-w": "Europa occidentale", "us": "America occidentale",
           "us-e": "America orientale", "cn": "Cina", "in": "India"}
CATEGORIE_GATEWAY = {"wg2", "wfcon"}
PAROLE_CONTATTO = ("door", "window", "porta", "finestra", "contact")

# codice Tuya -> (etichetta, unita)
MISURE = {
    "cur_power": ("Potenza", "W"),
    "illuminance": ("Luce", "lx"),
    "cur_voltage": ("Tensione", "V"),
    "cur_current": ("Corrente", "mA"),
    "total_forward_energy": ("Energia", "kWh"),
    "forward_energy_total": ("Energia", "kWh"),
    "va_temperature": ("Temperatura", "°C"),
    "temp_current": ("Temperatura", "°C"),
    "va_humidity": ("Umidità", "%"),
    "atmospheric_pressure": ("Pressione", "hPa"),
    "humidity_value": ("Umidità", "%"),
    "battery_percentage": ("Batteria", "%"),
}

blocco = threading.Lock()
blocco_stanze = threading.Lock()     # a parte: le stanze parlano con il cloud e possono essere lente
dispositivi = {}   # id -> riga di devices.json (le chiavi restano solo qui)
stati = {}         # id -> {"dps": {}, "agg": ora, "errore": testo}
lavoratori = []
padri = {}         # id dispositivo Zigbee -> id del suo gateway
di_connessione = {}  # id dispositivo -> Connessione
scansione = {"in_corso": False, "messaggio": "", "tipo": ""}   # tipo: "scan" o "sync"
pairing = {"in_corso": False, "messaggio": "", "zigbee": False, "trovati": []}
annulla_pairing = threading.Event()
scenari_tuya = []  # scenari "Tocca per eseguire" letti dal cloud
automazioni = []   # regole "quando il sensore ... allora ..."
in_attesa = {}     # id regola -> ora in cui eseguirla
partenze = {}      # id regola -> quando e partita nell'ultimo minuto
dal_gateway = {}   # id sensore -> ultimo dato arrivato in rete locale


def leggi_json(percorso, vuoto):
    try:
        return json.loads(percorso.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return vuoto


FILE_UMIDITA = CARTELLA / "umidita.json"    # sensori che un'umidita vera l'hanno mandata almeno una volta
umidita_vere = set(leggi_json(FILE_UMIDITA, []))


def umidita_finta(ident, percento):
    """Certi sensori di sola temperatura dichiarano anche l'umidita e mandano sempre 100: non e una misura.
    Chi ha mandato almeno una volta un valore piu basso ce l'ha davvero, e il suo 100 vale."""
    if percento >= 100:
        return ident not in umidita_vere
    if ident not in umidita_vere:
        umidita_vere.add(ident)
        try:
            FILE_UMIDITA.write_text(json.dumps(sorted(umidita_vere)), encoding="utf-8")
        except OSError as e:
            print("Umidita, elenco non salvato:", e, flush=True)
    return False


def aggiorna_stato(ident, dati):
    """Registra una risposta di tinytuya."""
    if not dati:
        return
    with blocco:
        stato = stati.setdefault(ident, {"dps": {}, "agg": None, "errore": ""})
        if "Err" in dati:
            stato["errore"] = str(dati.get("Error", "errore"))
            return
        dps = dati.get("dps") or (dati.get("data") or {}).get("dps")
        if dps:
            prima = valore_contatto(ident)
            dps = {str(k): v for k, v in dps.items()}
            registra(ident, stato, dps)
            dopo = valore_contatto(ident)
            if dispositivi.get(ident, {}).get("node_id"):
                ora_testo = time.strftime("%H:%M:%S")
                dal_gateway[ident] = ora_testo
                print(f"{ora_testo} DAL GATEWAY {dispositivi[ident].get('name')}: {dps} "
                      f"(contatto prima={prima} dopo={dopo})", flush=True)


def e_sensore(d, rete):
    if "z2m" in d:
        return any(i.get("code") == "doorcontact_state" for i in (d.get("mapping") or {}).values())
    codici = {info.get("code") for info in (d.get("mapping") or {}).values()}
    return e_sub(d, rete) and (d.get("category") == "mcs" or "doorcontact_state" in codici
                               or any(x in d.get("name", "").lower() for x in PAROLE_CONTATTO))


def tipo_apertura(d, scelti=None):
    """Cosa apre il sensore: quello scelto in Aspetto, altrimenti si indovina dal nome."""
    scelti = leggi_json(FILE_APERTURE, {}) if scelti is None else scelti
    if scelti.get(d["id"]) in TIPI_APERTURA:
        return scelti[d["id"]]
    nome = d.get("name", "").lower()
    for tipo, parole in (("cancello", ("cancell", "gate")), ("basculante", ("garage", "basculant", "serranda", "box")),
                         ("finestra", ("finestr", "window")), ("porta", ("porta", "door", "ingresso", "portone"))):
        if any(x in nome for x in parole):
            return tipo
    return "finestra"


def valore_contatto(ident):
    """True = aperto, False = chiuso, None = non e un sensore o non si sa."""
    d, stato = dispositivi.get(ident), stati.get(ident)
    if not d or not stato or not e_sensore(d, leggi_json(FILE_IP, {})):
        return None
    mappa = d.get("mapping") or {}
    trovato = None
    for dp, valore in sorted(stato["dps"].items(), key=lambda x: int(x[0])):
        codice = (mappa.get(dp) or {}).get("code", "")
        if isinstance(valore, bool) and not any(x in codice for x in ("tamper", "battery")):
            if trovato is None or codice == "doorcontact_state":
                trovato = valore
    return trovato


# Valori di testo dei sensori Tuya piu comuni: nome della condizione e delle voci
STATI_TESTO = {
    "pir": ("Movimento", {"pir": "rileva movimento", "none": "nessun movimento"}),
    "presence_state": ("Presenza", {"presence": "c'e qualcuno", "none": "non c'e nessuno"}),
    "vibration_state": ("Vibrazione", {"vibration": "sente una vibrazione", "none": "torna fermo"}),
    "watersensor_state": ("Acqua", {"alarm": "rileva acqua", "normal": "torna asciutto"}),
    "smoke_sensor_status": ("Fumo", {"alarm": "rileva fumo", "normal": "torna normale"}),
    "smoke_sensor_state": ("Fumo", {"alarm": "rileva fumo", "normal": "torna normale"}),
    "gas_sensor_status": ("Gas", {"alarm": "rileva gas", "normal": "torna normale"}),
    "gas_sensor_state": ("Gas", {"alarm": "rileva gas", "normal": "torna normale"}),
}
NOMI_BOOLEANI = {"doorcontact_state": "Apertura", "temper_alarm": "Manomissione"}


def valori_mappa(info):
    extra = info.get("values") or {}
    if isinstance(extra, str):
        try:
            extra = json.loads(extra)
        except ValueError:
            extra = {}
    return extra if isinstance(extra, dict) else {}


def condizioni(d, rete):
    """Le cose di un dispositivo che possono far partire un'automazione (dallo stato attuale)."""
    stato = stati.get(d["id"], {}).get("dps", {})
    mappa = d.get("mapping") or {}
    sensore = e_sensore(d, rete)
    voci = []
    contatto = valore_contatto(d["id"]) if sensore else None
    if contatto is not None:
        voci.append({"dp": "", "tipo": "contatto", "nome": "Apertura",
                     "opzioni": [["1", "si apre"], ["0", "si chiude"]],
                     "ora": "APERTA" if contatto else "CHIUSA"})
    if (mappa.get("129") or {}).get("code") == "button_action":     # anche prima della prima pressione
        ultime = scheda_tasto(d["id"])["ultime"]
        voci.append({"dp": "129", "tipo": "tasto", "nome": "Tasto",
                     "opzioni": [[v, PRESSIONI[v]] for v in valori_mappa(mappa["129"]).get("range", [])],
                     "ora": ultime[0]["cosa"] if ultime else "non ancora premuto"})
    for dp, valore in sorted(stato.items(), key=lambda x: int(x[0])):
        info = mappa.get(dp) or {}
        codice = info.get("code", "")
        extra = valori_mappa(info)
        if isinstance(valore, bool):
            if sensore:
                continue
            if codice.startswith("switch") or (not mappa and dp == "1"):
                piu_prese = sum(str(i.get("code", "")).startswith("switch_") for i in mappa.values()) > 1
                nome = "Interruttore"
                if codice.startswith("switch_") and piu_prese:
                    nome = nomi_tasti(d["id"]).get(str(dp)) or codice.replace("switch_", "Presa ")
                opzioni = [["1", "si accende"], ["0", "si spegne"]]
                ora = "acceso" if valore else "spento"
            elif codice in NOMI_BOOLEANI:
                nome = NOMI_BOOLEANI[codice]
                opzioni = [["1", "diventa attivo"], ["0", "torna normale"]]
                ora = "attivo" if valore else "normale"
            else:
                continue
            voci.append({"dp": dp, "tipo": "acceso", "nome": nome, "opzioni": opzioni, "ora": ora})
        elif codice in STATI_TESTO and isinstance(valore, str):
            nome, testi = STATI_TESTO[codice]
            voci.append({"dp": dp, "tipo": "testo", "nome": nome,
                         "opzioni": [[v, t] for v, t in testi.items()], "ora": testi.get(valore, valore)})
        elif (codice in MISURE or codice == "battery_percentage") and isinstance(valore, (int, float)):
            nome, unita = MISURE.get(codice, ("Batteria", "%"))
            scala = extra.get("scale", 0)
            unita = extra.get("unit") or unita
            if codice in CODICI_UMIDITA and umidita_finta(d["id"], valore / 10 ** scala):
                continue
            voci.append({"dp": dp, "tipo": "numero", "nome": nome, "scala": scala, "unita": unita,
                         "opzioni": [[">", "sale sopra"], ["<", "scende sotto"]],
                         "ora": f"{round(valore / 10 ** scala, 2)} {unita}"})
    return voci


# ---------------------------------------------------------------- alba e tramonto (calcolati qui, senza internet)
FILE_LUOGO = CARTELLA / "luogo.json"
CITTA = {v.rsplit(" ", 2)[0]: (float(v.rsplit(" ", 2)[1]), float(v.rsplit(" ", 2)[2])) for v in """Agrigento 37.31 13.58;Alessandria 44.91 8.61;Ancona 43.62 13.52;Aosta 45.74 7.32;Arezzo 43.46 11.88;Ascoli Piceno 42.85 13.58;Asti 44.90 8.21;Avellino 40.91 14.79
Bari 41.12 16.87;Barletta 41.32 16.28;Belluno 46.14 12.22;Benevento 41.13 14.78;Bergamo 45.70 9.67;Biella 45.56 8.05;Bologna 44.49 11.34;Bolzano 46.50 11.35;Brescia 45.54 10.21;Brindisi 40.64 17.94
Cagliari 39.22 9.12;Caltanissetta 37.49 14.06;Campobasso 41.56 14.66;Carbonia 39.17 8.52;Caserta 41.07 14.33;Catania 37.50 15.09;Catanzaro 38.91 16.59;Chieti 42.35 14.17;Como 45.81 9.09
Cosenza 39.30 16.25;Cremona 45.13 10.02;Crotone 39.08 17.13;Cuneo 44.39 7.55;Enna 37.57 14.28;Fermo 43.16 13.72;Ferrara 44.84 11.62;Firenze 43.77 11.26;Foggia 41.46 15.55;Forlì 44.22 12.04
Frosinone 41.64 13.35;Genova 44.41 8.93;Gorizia 45.94 13.62;Grosseto 42.76 11.11;Imperia 43.89 8.03;Isernia 41.59 14.23;La Spezia 44.10 9.82;L'Aquila 42.35 13.40;Latina 41.47 12.90
Lecce 40.35 18.17;Lecco 45.86 9.39;Livorno 43.55 10.31;Lodi 45.31 9.50;Lucca 43.84 10.50;Macerata 43.30 13.45;Mantova 45.16 10.79;Massa 44.04 10.14;Matera 40.67 16.60;Messina 38.19 15.55
Milano 45.46 9.19;Modena 44.65 10.92;Monza 45.58 9.27;Napoli 40.85 14.27;Novara 45.45 8.62;Nuoro 40.32 9.33;Olbia 40.92 9.50;Oristano 39.90 8.59;Padova 45.41 11.88;Palermo 38.12 13.36
Parma 44.80 10.33;Pavia 45.19 9.16;Perugia 43.11 12.39;Pesaro 43.91 12.91;Pescara 42.46 14.21;Piacenza 45.05 9.69;Pisa 43.72 10.40;Pistoia 43.93 10.92;Pordenone 45.96 12.66;Potenza 40.64 15.81
Prato 43.88 11.10;Ragusa 36.93 14.73;Ravenna 44.42 12.20;Reggio Calabria 38.11 15.65;Reggio Emilia 44.70 10.63;Rieti 42.40 12.86;Rimini 44.06 12.57;Roma 41.90 12.50;Rovigo 45.07 11.79
Salerno 40.68 14.77;Sassari 40.73 8.56;Savona 44.31 8.48;Siena 43.32 11.33;Siracusa 37.08 15.29;Sondrio 46.17 9.87;Taranto 40.47 17.24;Teramo 42.66 13.70;Terni 42.56 12.65;Torino 45.07 7.69
Trapani 38.02 12.51;Trento 46.07 11.12;Treviso 45.67 12.24;Trieste 45.65 13.78;Udine 46.06 13.24;Varese 45.82 8.83;Venezia 45.44 12.32;Verbania 45.92 8.55;Vercelli 45.32 8.42
Verona 45.44 10.99;Vibo Valentia 38.68 16.10;Vicenza 45.55 11.55;Viterbo 42.42 12.11""".replace("\n", ";").split(";")}


def sole(giorno, lat, lon):
    """(alba, tramonto) in secondi UTC per quel giorno (un date), oppure None dove il sole non sorge o non tramonta.
    Formule NOAA: ogni istante viene calcolato due volte, la seconda con il sole di quell'ora."""
    base = calendar.timegm(giorno.timetuple())
    istanti = []
    for verso in (1, -1):
        minuti = 720 - 4 * lon
        for _ in range(2):
            t = ((base + minuti * 60) / 86400 + 2440587.5 - 2451545) / 36525
            media = math.radians((280.46646 + t * (36000.76983 + t * 0.0003032)) % 360)
            m = math.radians(357.52911 + t * (35999.05029 - 0.0001537 * t))
            ecc = 0.016708634 - t * (0.000042037 + 0.0000001267 * t)
            centro = (math.sin(m) * (1.914602 - t * (0.004817 + 0.000014 * t))
                      + math.sin(2 * m) * (0.019993 - 0.000101 * t) + math.sin(3 * m) * 0.000289)
            nodo = math.radians(125.04 - 1934.136 * t)
            apparente = media + math.radians(centro - 0.00569 - 0.00478 * math.sin(nodo))
            obliquita = math.radians(23 + (26 + (21.448 - t * (46.815 + t * (0.00059 - t * 0.001813))) / 60) / 60
                                     + 0.00256 * math.cos(nodo))
            declinazione = math.asin(math.sin(obliquita) * math.sin(apparente))
            y = math.tan(obliquita / 2) ** 2
            equazione = 4 * math.degrees(y * math.sin(2 * media) - 2 * ecc * math.sin(m)
                                         + 4 * ecc * y * math.sin(m) * math.cos(2 * media)
                                         - 0.5 * y * y * math.sin(4 * media) - 1.25 * ecc * ecc * math.sin(2 * m))
            f = math.radians(lat)
            coseno = math.cos(math.radians(90.833)) / (math.cos(f) * math.cos(declinazione)) - math.tan(f) * math.tan(declinazione)
            if not -1 <= coseno <= 1:
                return None
            minuti = 720 - 4 * (lon + verso * math.degrees(math.acos(coseno))) - equazione
        istanti.append(base + minuti * 60)
    return tuple(istanti)


def luogo():
    salvato = leggi_json(FILE_LUOGO, {})
    return salvato if "lat" in salvato and "lon" in salvato else None


def sole_del_giorno(ora=None):
    """{"nome", "alba": "07:37", "tramonto": "16:46"} per oggi, oppure None se la città non è stata scelta."""
    dove = luogo()
    if not dove:
        return None
    oggi = sole(datetime.date.fromtimestamp(ora or time.time()), dove["lat"], dove["lon"])
    if not oggi:
        return None
    alba, tramonto = (time.strftime("%H:%M", time.localtime(t + 30)) for t in oggi)
    return {"nome": dove.get("nome", ""), "alba": alba, "tramonto": tramonto}


def istante_sole(cond, ora):
    """Quando scatta oggi una regola legata al sole (secondi), oppure None."""
    dove = luogo()
    oggi = dove and sole(datetime.date.fromtimestamp(ora), dove["lat"], dove["lon"])
    return oggi[0 if cond["dp"] == "alba" else 1] + cond.get("scarto", 0) * 60 if oggi else None


def tocca_al_sole(r, ora):
    """Vero una sola volta al giorno, all'ora giusta (con 10 minuti di margine dopo un riavvio)."""
    t = istante_sole(r["cond"], ora)
    giorno = datetime.date.fromtimestamp(ora).isoformat()
    if t is None or r.get("sole_fatto") == giorno or not t <= ora < t + 600:
        return False
    r["sole_fatto"] = giorno
    salva_automazioni()
    return True


def quando_sole(dp, scarto):
    """"al tramonto", "30 minuti prima del tramonto", "15 minuti dopo l'alba"."""
    if not scarto:
        return "all'alba" if dp == "alba" else "al tramonto"
    quanto = "1 minuto" if abs(scarto) == 1 else f"{abs(scarto)} minuti"
    if scarto < 0:
        return f"{quanto} prima " + ("dell'alba" if dp == "alba" else "del tramonto")
    return f"{quanto} dopo " + ("l'alba" if dp == "alba" else "il tramonto")


class Luogo(BaseModel):
    citta: str = ""
    lat: float | None = None
    lon: float | None = None


def cond_di(r):
    """La condizione di una regola (le regole vecchie hanno solo 'aperto')."""
    return r.get("cond") or {"tipo": "contatto", "valore": r.get("aperto", True)}


def condizione_vera(r):
    """True / False, oppure None se lo stato non si conosce."""
    c = cond_di(r)
    if c["tipo"] in ("sole", "tasto"):      # non sono stati che cambiano: il sole lo guarda motore(), il tasto premuto()
        return None
    if c["tipo"] == "contatto":
        aperto = valore_contatto(r["sensore"])
        return None if aperto is None else aperto == c["valore"]
    valore = stati.get(r["sensore"], {}).get("dps", {}).get(c["dp"])
    if valore is None:
        return None
    if c["tipo"] == "numero":
        if not isinstance(valore, (int, float)):
            return None
        misura = valore / 10 ** c.get("scala", 0)
        return misura > c["valore"] if c["op"] == ">" else misura < c["valore"]
    return valore == c["valore"]


def valore_ora(r):
    if cond_di(r)["tipo"] == "sole":
        t = istante_sole(r["cond"], time.time())
        return "alle " + time.strftime("%H:%M", time.localtime(t + 30)) if t else "scegli la città in Impostazioni, Data e ora"
    d = dispositivi.get(r["sensore"])
    if not d:
        return "dispositivo non trovato"
    dp = cond_di(r).get("dp", "")
    voce = next((v for v in condizioni(d, leggi_json(FILE_IP, {})) if v["dp"] == dp), None)
    return voce["ora"] if voce else "sconosciuto"


def evento(r, vera):
    """La condizione di una regola e appena cambiata."""
    if not r["attiva"]:
        print(f"Automazione {r['nome']} saltata: e disattivata", flush=True)
    elif not vera:
        in_attesa.pop(r["id"], None)   # tornato indietro prima del ritardo
    else:
        ora = time.time()
        recenti = [t for t in partenze.get(r["id"], []) if ora - t < 60]
        if len(recenti) >= 6 and cond_di(r)["tipo"] != "tasto":   # (un tasto lo preme una persona) due regole che si rincorrono, o un valore che balla sulla soglia
            print(f"Automazione {r['nome']} sospesa: partita troppe volte in un minuto", flush=True)
        else:
            partenze[r["id"]] = recenti + [ora]
            in_attesa[r["id"]] = ora + r["ritardo"]


def salva_automazioni():
    FILE_AUTOMAZIONI.write_text(json.dumps(automazioni, indent=2), encoding="utf-8")


def chiama_telegram(token, metodo, parametri=None):
    """Chiama il bot Telegram. Gli errori non riportano mai il token."""
    dati = urllib.parse.urlencode(parametri or {}).encode()
    try:
        with urllib.request.urlopen(f"https://api.telegram.org/bot{token}/{metodo}", data=dati, timeout=10) as r:
            return json.load(r)["result"]
    except urllib.error.HTTPError as e:
        try:
            motivo = json.load(e).get("description", "")
        except ValueError:
            motivo = ""
        if e.code in (401, 404):
            motivo = "token del bot non valido"
        elif "chat not found" in motivo:
            motivo = "chat non trovata: controlla il chat ID e scrivi prima un messaggio al bot"
        raise RuntimeError(motivo or f"errore {e.code}")
    except (urllib.error.URLError, OSError, ValueError, KeyError):
        raise RuntimeError("Telegram non raggiungibile: il sistema e collegato a internet?")


def invia_telegram(testo):
    conf = leggi_json(FILE_TELEGRAM, {})
    if not conf.get("token") or not conf.get("chat"):
        raise RuntimeError("Telegram non configurato")
    for chat in conf["chat"]:
        chiama_telegram(conf["token"], "sendMessage", {"chat_id": chat, "text": testo})


suoneria_blocco = threading.Lock()
VIE_AVVISI = ("diretta", "app", "ntfy")      # app Raptor Hub dalla Raspberry, app tramite ntfy, app ntfy
avvisi_versione = [int(time.time())]         # cambia a ogni novita: chi aspetta risponde subito
telefoni_in_ascolto = {}                     # sigla del telefono -> ultima volta che si e fatto sentire


def via_avvisi(conf):
    return conf.get("via") if conf.get("via") in VIE_AVVISI else "ntfy"


# come avvisa l'app Raptor Hub quando l'allarme scatta, e i suoni fra cui scegliere (gli stessi che ha l'app)
COME_AVVISA = ("suono", "chiamata", "vibra", "solo_chiamata")
SUONI = (("sirena", "Sirena"), ("antifurto", "Antifurto"), ("bitonale", "Due toni"),
         ("trillo", "Sveglia"), ("squillo", "Telefono classico"), ("tromba", "Tromba"))
AVVISO_BASE = {"come": "suono", "suono": "sirena", "forte": True}


def scelta_avviso():
    salvata = leggi_json(FILE_ALLARME, {}).get("avviso") or {}
    return {"come": salvata.get("come") if salvata.get("come") in COME_AVVISA else AVVISO_BASE["come"],
            "suono": salvata.get("suono") if salvata.get("suono") in dict(SUONI) else AVVISO_BASE["suono"],
            "forte": bool(salvata.get("forte", AVVISO_BASE["forte"]))}


def onda_suono(nome):
    """Il file audio (WAV) di un suono dell'allarme: si calcola qui, senza file da portarsi dietro."""
    passo = 22050
    # ogni pezzo: (secondi, frequenza all'inizio, frequenza alla fine, forma); frequenza 0 = silenzio
    pezzi = {
        "sirena": [(.4, 990, 990, "quadra"), (.4, 740, 740, "quadra")] * 2,
        "antifurto": [(.25, 700, 1650, "quadra"), (.25, 1650, 700, "quadra")] * 4,
        "bitonale": [(.5, 960, 960, "piena"), (.5, 770, 770, "piena")] * 2,
        "trillo": [(.09, 2050, 2050, "quadra"), (.06, 0, 0, "")] * 4 + [(.45, 0, 0, "")],
        "squillo": [(.45, 425, 425, "campana"), (.2, 0, 0, ""), (.45, 425, 425, "campana"), (1.6, 0, 0, "")],
        "tromba": [(.22, 440, 440, "ottone"), (.04, 0, 0, ""), (.22, 554, 554, "ottone"), (.04, 0, 0, ""),
                   (.62, 659, 659, "ottone"), (.4, 0, 0, "")],
    }[nome]
    campioni, fase = array.array("h"), 0.0
    for durata, da, a, forma in pezzi:
        quanti, bordo = int(durata * passo), int(.006 * passo)
        for n in range(quanti):
            if not da:
                campioni.append(0)
                continue
            fase += 2 * math.pi * (da + (a - da) * n / quanti) / passo
            if forma == "quadra":
                v = (math.sin(fase) + math.sin(3 * fase) / 3 + math.sin(5 * fase) / 5) / .94
            elif forma == "piena":
                v = (math.sin(fase) + .5 * math.sin(2 * fase) + .25 * math.sin(3 * fase)) / 1.3
            elif forma == "campana":      # due note vicine battute venti volte al secondo, come i vecchi telefoni
                battito = .55 + .45 * math.copysign(1, math.sin(2 * math.pi * 20 * n / passo))
                v = (math.sin(fase) + math.sin(2 * fase) * .6 + math.sin(fase * 2.12) * .6) / 1.8 * battito
            else:
                v = sum(math.sin(k * fase) / k for k in range(1, 7)) / 1.9
            dolce = min(1.0, n / bordo, (quanti - n) / bordo)      # senza schiocchi fra un pezzo e l'altro
            campioni.append(int(max(-1.0, min(1.0, v)) * dolce * 30000))
    if sys.byteorder == "big":
        campioni.byteswap()
    uscita = io.BytesIO()
    with wave.open(uscita, "wb") as w:
        w.setnchannels(1)
        w.setsampwidth(2)
        w.setframerate(passo)
        w.writeframes(campioni.tobytes())
    return uscita.getvalue()


@functools.lru_cache(maxsize=None)
def suono_pronto(nome):
    return onda_suono(nome)


def novita_avvisi():
    avvisi_versione[0] += 1


def invia_ntfy(titolo, testo, sigla=""):
    """Avviso a priorita massima all'app ntfy: e quello che fa suonare il telefono."""
    nome = leggi_json(FILE_NTFY, {}).get("nome")
    if not nome:
        raise RuntimeError("Allarme che suona non ancora attivato")
    dati = {"topic": nome, "title": titolo, "message": testo, "priority": 5, "tags": ["rotating_light"]}
    if sigla:
        dati["sequence_id"] = sigla      # serve per poterla togliere dal telefono
    chiedi_ntfy(urllib.request.Request(NTFY, data=json.dumps(dati).encode(), headers={"Content-Type": "application/json"}))


def chiedi_ntfy(richiesta):
    try:
        with urllib.request.urlopen(richiesta, timeout=10) as r:
            r.read()
    except urllib.error.HTTPError as e:
        raise RuntimeError("ntfy ha ricevuto troppi avvisi, riprova piu tardi" if e.code == 429 else f"ntfy ha risposto {e.code}")
    except OSError:
        raise RuntimeError("ntfy non raggiungibile: il sistema e collegato a internet?")


def nuovo_squillo(titolo="", testo="", prova=False):
    """Il nome di una notifica che suona, tenuto da parte finche non viene fermata (anche dopo un riavvio)."""
    sigla = "allarme-" + secrets.token_hex(8)
    with suoneria_blocco:
        conf = leggi_json(FILE_NTFY, {})
        voce = {"sigla": sigla, "titolo": titolo, "testo": testo, "ora": int(time.time()), "prova": prova}
        scrivi_riservato(FILE_NTFY, dict(conf, squilli=(conf.get("squilli", []) + [sigla])[-10:],
                                         suonano=(conf.get("suonano", []) + [voce])[-10:]))
    novita_avvisi()
    return sigla


def da_fermare(sigla):
    return sigla not in leggi_json(FILE_NTFY, {}).get("squilli", [])


def zittisci_ntfy(nome, sigla):
    """Segna la notifica come letta: l'app ntfy (1.26 o successiva) la toglie e smette di suonare."""
    chiedi_ntfy(urllib.request.Request(f"{NTFY}{nome}/{sigla}/clear", method="PUT"))


def ferma_squilli():
    """Ferma il telefono che sta suonando. Non fa aspettare chi disinserisce."""
    with suoneria_blocco:
        conf = leggi_json(FILE_NTFY, {})
        sigle = conf.pop("squilli", [])
        conf.pop("suonano", None)
        if not sigle:
            return False
        scrivi_riservato(FILE_NTFY, conf)
    novita_avvisi()
    if via_avvisi(conf) == "diretta":
        return True          # nessun servizio esterno: l'app lo vede chiedendo alla Raspberry

    def manda():
        for _ in range(12):
            try:
                while sigle:
                    zittisci_ntfy(conf.get("nome"), sigle[0])
                    sigle.pop(0)
                return
            except RuntimeError as e:
                print("Suoneria non fermata:", e, flush=True)
                time.sleep(10)
    threading.Thread(target=manda, daemon=True).start()
    return True


def esegui_azione(azione):
    if azione["tipo"] == "telegram":
        return "eseguita"      # il messaggio lo manda esegui_regola
    try:
        if azione["tipo"] == "temperatura":
            return imposta_temperature(azione)
        if azione["tipo"] == "scenario":
            r = apri_cloud().cloudrequest(
                f"/v1.0/homes/{azione['casa']}/scenes/{azione['id']}/trigger", action="POST")
            controlla_risposta(r)
        else:
            with blocco:
                w = di_connessione.get(azione["id"])
                errore = stati.get(azione["id"], {}).get("errore")
            if not w or errore:
                return "dispositivo non raggiungibile"
            libera_uscita(azione["id"])
            w.comandi.put((azione["id"], azione["dp"], azione["acceso"]))
        return "eseguita"
    except Exception as e:
        return f"errore: {e}"


def gradi_scritti(gradi):
    return f"{gradi:g}°".replace(".", ",")


def imposta_temperature(azione):
    """Come un comando a mano sul termostato, dato da un'automazione (per esempio con un tasto)."""
    gradi, problemi = azione["gradi"], []
    with blocco:
        tutte, centrale = termostato["zone"], termostato["centralizzato"]
        scelte_stanze = set(azione["stanze"])
        zone = [z for z in tutte if "casa" in scelte_stanze or z["id"] in scelte_stanze]
        libere = []
        for ident in azione["valvole"]:     # una valvola che ora sta in una stanza segue la stanza
            sue = [z for z in tutte if ident in z.get("testine", [])]
            if sue:
                zone += [z for z in sue if z not in zone]
            else:
                libere.append(ident)
        if centralizzata := bool(centrale and (scelte_stanze or zone)):
            zone = [termostato["casa"]]
        if (zone or (scelte_stanze and not libere)) and not termostato["attivo"]:
            problemi.append("il termostato è spento")
        elif scelte_stanze and not zone and not libere:
            problemi.append("le stanze scelte non esistono più")
        else:
            for z in zone:
                imposta_gradi(z, gradi)
                nome = "Casa" if centralizzata else z["nome"]
                annota("termostato", f"{nome}: impostati {gradi_scritti(gradi)}")
            if zone:
                riprendi_valvole(tutte if centralizzata else zone)
                salva_termostato()
    for ident in libere:
        esito = gradi_a_valvola(ident, gradi)
        if esito:
            problemi.append(esito)
    regola_termostato()
    return "; ".join(problemi) if problemi else "eseguita"


def gradi_a_valvola(ident, gradi):
    """Una testina che non sta in nessuna stanza: i gradi vanno scritti su di lei (la caldaia non la chiama)."""
    with blocco:
        d = dispositivi.get(ident)
        voci = dp_testina(d)
        if not voci:
            return "una valvola scelta non c'è più"
        w, stato = di_connessione.get(ident), stati.get(ident, {})
        if not w or stato.get("errore"):
            return f"{d.get('name', 'valvola')} non raggiungibile"
        scala, basso, alto, passo = limiti_testina(voci)
        grezzo = int(min(alto, max(basso, round(gradi * scala / passo) * passo)))
        comandi = []
        if "mode" in voci and "manual" in (voci["mode"][1].get("range") or []) and stato.get("dps", {}).get(voci["mode"][0]) != "manual":
            comandi.append((voci["mode"][0], "manual"))
        if "switch" in voci:
            comandi.append((voci["switch"][0], True))
        comandi.append((voci["temp_set"][0], grezzo))
        a_mano.pop(ident, None)
        voluto_testina.pop(ident, None)
        if ident in termostato["testine"]:       # appena tolta da una stanza: da adesso e libera
            termostato["testine"].remove(ident)
            salva_termostato()
    sblocca_testina(ident, True)
    for dp, valore in comandi:
        w.comandi.put((ident, dp, valore))
    annota("termostato", f"{d.get('name', 'Valvola')}: impostati {gradi_scritti(gradi)}")
    return ""


def azioni_di(r):
    """Le cose da fare di una regola (le regole vecchie ne hanno una sola)."""
    return r.get("azioni") or [r["azione"]]


def etichette(r):
    """I pezzi brevi mostrati sotto il nome dell'automazione: cosa la fa partire e cosa fa."""
    m = re.match(r"Quando (.*?)(?:, dopo \d+ secondi)?: ", r.get("descrizione", ""))
    quando = m.group(1) if m else r.get("descrizione", "")
    fa = []
    for a in azioni_di(r):
        if a["tipo"] == "dispositivo":
            d = dispositivi.get(a["id"]) or {}
            mappa = d.get("mapping") or {}
            codice = (mappa.get(a["dp"]) or {}).get("code", "")
            testo = f"{'Accendi' if a['acceso'] else 'Spegni'} {d.get('name', 'dispositivo eliminato')}"
            if sum(str(i.get("code", "")).startswith("switch_") for i in mappa.values()) > 1:
                testo += " · " + nome_tasto(a["id"], a["dp"], codice)
            fa.append({"tipo": "accendi" if a["acceso"] else "spegni", "testo": testo})
        elif a["tipo"] == "temperatura":
            nomi = {z["id"]: z["nome"] for z in termostato["zone"]}
            nomi["casa"] = "Casa"
            a_chi = [nomi.get(x, "stanza eliminata") for x in a["stanze"]] + \
                [(dispositivi.get(x) or {}).get("name", "valvola eliminata") for x in a["valvole"]]
            fa.append({"tipo": "temperatura", "testo": f"{gradi_scritti(a['gradi'])} · {', '.join(a_chi)}"})
        elif a["tipo"] == "scenario":
            s = next((s for s in scenari_tuya if s["id"] == a["id"]), None)
            nome = s["nome"] if s else a.get("testo", "").replace("avvia lo scenario ", "")
            fa.append({"tipo": "scenario", "testo": f"Scenario {nome}".strip()})
    if r.get("messaggio") or any(a["tipo"] == "telegram" for a in azioni_di(r)):
        fa.append({"tipo": "telegram", "testo": "Telegram"})
    return {"quando": quando, "fa": fa}


def esegui_regola(r):
    azioni = azioni_di(r)
    esiti = [(a, esegui_azione(a)) for a in azioni]     # una che fallisce non ferma le altre
    falliti = [f"{a.get('testo', '')}: {e}" if len(azioni) > 1 else e for a, e in esiti if e != "eseguita"]
    esito = "; ".join(falliti) if falliti else "eseguita"
    if r.get("messaggio"):
        testo = r["messaggio"]
        if esito != "eseguita":
            testo += f"\nAttenzione, comando non eseguito: {esito}"
        try:
            invia_telegram(testo)
            esito += " · Telegram inviato"
        except RuntimeError as e:
            esito += f" · Telegram: {e}"
    r["ultima"] = time.strftime("%d/%m ") + orario() + " · " + esito
    print("AUTOMAZIONE", r["nome"], "->", esito, flush=True)
    annota("automazioni", f"{r['nome'] or r.get('descrizione', 'Automazione')}: {esito}")
    with blocco:
        salva_automazioni()


def motore():
    """Controlla le condizioni delle regole (gli stessi valori mostrati in pagina) ed esegue le azioni."""
    visti = {}
    pronto_da = time.time() + 10   # all'avvio lo stato si sta ancora allineando: non agire
    while True:
        time.sleep(0.3)
        try:
            with blocco:
                ora = time.time()
                for r in automazioni:
                    vera = condizione_vera(r)
                    if vera is None:
                        continue
                    if r["id"] in visti and visti[r["id"]] != vera and ora >= pronto_da:
                        print(time.strftime("%H:%M:%S"), "CONDIZIONE", r["nome"],
                              "VERA" if vera else "non piu vera", flush=True)
                        evento(r, vera)
                    visti[r["id"]] = vera
                for r in automazioni:
                    if cond_di(r)["tipo"] == "sole" and ora >= pronto_da and tocca_al_sole(r, ora):
                        print(time.strftime("%H:%M:%S"), "SOLE", r["nome"], flush=True)
                        evento(r, True)
                pronte = [r for r in automazioni if in_attesa.get(r["id"], ora + 1) <= ora]
                for r in pronte:
                    del in_attesa[r["id"]]
            for r in pronte:
                threading.Thread(target=esegui_regola, args=(r,), daemon=True).start()
        except Exception as e:  # il motore non deve mai fermarsi
            print("Errore nelle automazioni:", repr(e), flush=True)


def segna_movimento(ident, stato, dps):
    """Ricorda data e ora quando un sensore passa a "movimento" (va chiamata prima di aggiornare lo stato)."""
    mappa = dispositivi.get(ident, {}).get("mapping") or {}
    for dp, valore in dps.items():
        if (mappa.get(dp) or {}).get("code") in ("pir", "presence_state", "vibration_state"):
            if valore != "none" and stato["dps"].get(dp) != valore:
                momenti = leggi_json(FILE_MOVIMENTI, {})
                momenti[ident] = time.time()
                FILE_MOVIMENTI.write_text(json.dumps(momenti), encoding="utf-8")


FILE_REGISTRO = CARTELLA / "registro.json"
REGISTRO_MAX = 3000
registro, registro_blocco, registro_nuovo = [], threading.Lock(), threading.Event()


EVENTI = CARTELLA / "eventi"                # un file per giorno, per scaricare o spedire il registro
EVENTI_GIORNI = 400
da_archiviare = []


def annota(tipo, testo, colore=""):
    """Una riga del registro: [quando, tipo, testo] e, per l'allarme, il colore."""
    riga = [round(time.time()), tipo, str(testo)[:200]] + ([colore] if colore else [])
    with registro_blocco:
        registro.append(riga)
        da_archiviare.append(riga)
        del registro[:-REGISTRO_MAX]
    registro_nuovo.set()


def giorno_di(quando):
    return time.strftime("%Y-%m-%d", time.localtime(quando))


def archivia(righe):
    """Accoda le righe al file del loro giorno (solo aggiunte: la scheda di memoria si consuma meno)."""
    per_giorno = {}
    for r in righe:
        per_giorno.setdefault(giorno_di(r[0]), []).append(r)
    EVENTI.mkdir(exist_ok=True)
    for giorno, nuove in per_giorno.items():
        file = EVENTI / f"{giorno}.jsonl"
        if not file.exists():
            limite = giorno_di(time.time() - EVENTI_GIORNI * 86400)
            for vecchio in EVENTI.glob("*.jsonl"):
                if vecchio.stem < limite:
                    vecchio.unlink(missing_ok=True)
        with file.open("a", encoding="utf-8") as f:
            f.write("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in nuove))


def leggi_giorno(giorno):
    """Le righe di un giorno, dalla piu vecchia: quelle su file e quelle non ancora scritte."""
    righe = []
    with registro_blocco:
        try:
            for linea in (EVENTI / f"{giorno}.jsonl").read_text(encoding="utf-8").splitlines():
                try:
                    righe.append(json.loads(linea))
                except ValueError:
                    pass            # riga troncata da una mancanza di corrente
        except OSError:
            pass
        righe += [r for r in da_archiviare if giorno_di(r[0]) == giorno]
    return righe


def giorni_registrati():
    with registro_blocco:
        return sorted({f.stem for f in EVENTI.glob("*.jsonl")} | {giorno_di(r[0]) for r in da_archiviare})


def salva_registro():
    if registro_nuovo.is_set():
        registro_nuovo.clear()
        with registro_blocco:
            FILE_REGISTRO.write_text(json.dumps(registro, ensure_ascii=False), encoding="utf-8")
            archivia(da_archiviare)
            da_archiviare.clear()


def segui_registro():
    while True:
        time.sleep(20)       # a gruppi, per non consumare la scheda di memoria
        try:
            salva_registro()
        except Exception as e:
            print("Registro non salvato:", e, flush=True)


FILE_TASTI = CARTELLA / "tasti.json"      # i nomi dati ai tasti: {dispositivo: {dp: nome}}


def nomi_tasti(ident):
    return leggi_json(FILE_TASTI, {}).get(ident, {})


def nome_tasto(ident, dp, codice):
    """Il nome scelto, oppure "presa 1", "USB 1"."""
    dato = nomi_tasti(ident).get(str(dp))
    if dato:
        return dato
    pezzo = str(codice).replace("switch_", "")
    return f"USB {pezzo[3:]}".strip() if pezzo.startswith("usb") else f"presa {pezzo}"


def annota_cambi(ident, vecchi, contatto_prima, dps):
    """Porte, movimento e interruttori: si scrive solo cio che cambia davvero."""
    d = dispositivi.get(ident)
    if not d:
        return
    nome, mappa = d.get("name", ident), d.get("mapping") or {}
    adesso = valore_contatto(ident)
    if contatto_prima is not None and adesso is not None and adesso != contatto_prima:
        annota("porte", f"{nome}: {'aperta' if adesso else 'chiusa'}")
    prese = [k for k, i in mappa.items() if str((i or {}).get("code", "")).startswith("switch")]
    for dp, valore in dps.items():
        codice = (mappa.get(dp) or {}).get("code", "")
        if dp not in vecchi or vecchi[dp] == valore:
            continue
        if codice == "pir":
            annota("movimento", f"{nome}: {'movimento rilevato' if valore == 'pir' else 'nessun movimento'}")
        elif codice == "vibration_state":
            annota("movimento", f"{nome}: {'vibrazione rilevata' if valore == 'vibration' else 'di nuovo fermo'}")
        elif dp in prese and isinstance(valore, bool):
            caldaia = any((r["id"], r["dp"]) == (ident, dp) for r in termostato["caldaia"])
            uscita = f" · {nome_tasto(ident, dp, codice)}" if len(prese) > 1 else ""
            annota("caldaia" if caldaia else "rele", f"{'Caldaia: ' if caldaia else ''}{nome}{uscita} {'acceso' if valore else 'spento'}")


def registra(ident, stato, dps):
    """Salva lo stato (va chiamata con il blocco preso)."""
    segna_movimento(ident, stato, dps)
    vecchi, contatto_prima = dict(stato["dps"]), valore_contatto(ident)
    stato["dps"].update(dps)
    # per lo Zigbee vale l'ora dell'ultimo segnale vero: Zigbee2MQTT rimanda anche i valori che ha in memoria
    stato.update(agg=min(time.time(), visto.get(ident) or time.time()), errore="", salvato=False)
    annota_cambi(ident, vecchi, contatto_prima, dps)
    allarme_evento(ident, vecchi, contatto_prima, dps)
    if dispositivi.get(ident, {}).get("node_id"):
        memoria = leggi_json(FILE_STATI, {})
        nuovo = {"dps": stato["dps"], "agg": stato["agg"]}
        # anche se i valori non cambiano va ricordato quando ha parlato (al piu una volta al minuto)
        vecchio = memoria.get(ident, {})
        if vecchio.get("dps") != nuovo["dps"] or abs(nuovo["agg"] - (vecchio.get("agg") or 0)) > 60:
            memoria[ident] = nuovo
            FILE_STATI.write_text(json.dumps(memoria), encoding="utf-8")


def recupera_dal_cloud(ids):
    """I sensori a batteria trasmettono solo se cambiano: lo stato iniziale lo da il cloud."""
    try:
        cloud = apri_cloud()
    except Exception as e:
        print("Stato dal cloud non disponibile:", e)
        return
    for ident in ids:
        inizio = time.time()
        try:
            risposta = cloud.getstatus(ident)
            controlla_risposta(risposta)
            with blocco:
                mappa = dispositivi.get(ident, {}).get("mapping") or {}
                numeri = {v.get("code"): dp for dp, v in mappa.items()}
                numeri.setdefault("doorcontact_state", "1")
                dps = {numeri[x["code"]]: x["value"] for x in risposta["result"] if x["code"] in numeri}
                stato = stati.setdefault(ident, {"dps": {}, "agg": None, "errore": ""})
                # un dato arrivato nel frattempo dal gateway e piu recente
                recente = stato["agg"] and stato["agg"] >= inizio and not stato.get("salvato")
                if dps and not recente:
                    registra(ident, stato, dps)
        except Exception as e:
            print("Stato dal cloud fallito:", e)


# ---------------------------------------------------------------- Zigbee senza Tuya (Zigbee2MQTT)
# La chiavetta USB parla con Zigbee2MQTT, che passa tutto al broker Mosquitto di questa Raspberry.
# Qui ogni suo dispositivo diventa una riga come quelle di Tuya, cosi automazioni, stanze e
# termostato lo usano senza sapere da dove arriva.

FILE_Z2M = CARTELLA / "z2m.json"      # dispositivi di Zigbee2MQTT visti l'ultima volta
MQTT_INDIRIZZO = ("127.0.0.1", 1883)
Z2M = "zigbee2mqtt/"
COORDINATORE = "z2m-coordinatore"
# proprieta di Zigbee2MQTT -> (dp fisso, codice usato dal pannello, decimali)
Z2M_NUMERI = {"temperature": (101, "va_temperature", 1), "local_temperature": (102, "temp_current", 1),
              "humidity": (103, "va_humidity", 1), "battery": (104, "battery_percentage", 0),
              "illuminance": (105, "illuminance", 0), "power": (106, "cur_power", 1),
              "voltage": (107, "cur_voltage", 1), "current": (108, "cur_current", 0),
              "energy": (109, "total_forward_energy", 2), "pressure": (111, "atmospheric_pressure", 0),
              "current_heating_setpoint": (110, "temp_set", 1), "occupied_heating_setpoint": (110, "temp_set", 1)}
# proprieta si/no -> (dp, codice, valore se vero, valore se falso)
Z2M_SINO = {"contact": (121, "doorcontact_state", False, True), "tamper": (122, "temper_alarm", True, False),
            "occupancy": (123, "pir", "pir", "none"), "presence": (124, "presence_state", "presence", "none"),
            "water_leak": (125, "watersensor_state", "alarm", "normal"),
            "smoke": (126, "smoke_sensor_state", "alarm", "normal"),
            "gas": (127, "gas_sensor_state", "alarm", "normal"),
            "vibration": (128, "vibration_state", "vibration", "none")}


# quello che una testina puo dire della sua valvola (non tutti i modelli lo dicono)
Z2M_RISCONTRO = {"running_state": (134, "running_state"), "valve_state": (135, "valve_state"),
                 "pi_heating_demand": (136, "valve_percent"), "position": (136, "valve_percent"),
                 "valve_position": (136, "valve_percent"), "heating_valve_position": (136, "valve_percent")}


class Mqtt:
    """Il minimo del protocollo MQTT che serve: cosi non c'e niente da installare."""

    def __init__(self):
        self.presa = None
        self.scrivo = threading.Lock()

    @staticmethod
    def pacchetto(testa, corpo):
        lungo, n = bytearray(), len(corpo)
        while True:
            n, resto = divmod(n, 128)
            lungo.append(resto | (128 if n else 0))
            if not n:
                return bytes([testa]) + bytes(lungo) + corpo

    @staticmethod
    def testo(s):
        b = s.encode("utf-8")
        return len(b).to_bytes(2, "big") + b

    def invia(self, dati):
        with self.scrivo:
            if not self.presa:
                raise OSError("Zigbee2MQTT non raggiungibile")
            self.presa.sendall(dati)

    def pubblica(self, argomento, contenuto):
        self.invia(self.pacchetto(0x30, self.testo(argomento) + json.dumps(contenuto).encode("utf-8")))

    def ascolta(self, argomento, ricevi):
        """Si collega e passa i messaggi a ricevi(); ritorna solo con un errore."""
        presa = socket.create_connection(MQTT_INDIRIZZO, timeout=5)
        try:
            presa.settimeout(1)
            with self.scrivo:
                self.presa = presa
            self.invia(self.pacchetto(0x10, self.testo("MQTT") + bytes([4, 2, 0, 60])
                                      + self.testo(f"casahub-{uuid.uuid4().hex[:8]}")))
            self.invia(self.pacchetto(0x82, b"\x00\x01" + self.testo(argomento) + b"\x00"))
            buffer, battito = bytearray(), time.time()
            while True:
                try:
                    pezzo = presa.recv(65536)
                    if not pezzo:
                        raise OSError("collegamento chiuso")
                    buffer += pezzo
                except socket.timeout:
                    pass
                while len(buffer) >= 2:
                    lungo, i = 0, 1
                    while i < len(buffer) and i <= 4:
                        lungo += (buffer[i] & 127) << 7 * (i - 1)
                        i += 1
                        if not buffer[i - 1] & 128:
                            break
                    else:
                        break
                    if len(buffer) < i + lungo:
                        break
                    testa, corpo = buffer[0], bytes(buffer[i:i + lungo])
                    del buffer[:i + lungo]
                    if testa >> 4 == 3:
                        n = int.from_bytes(corpo[:2], "big")
                        inizio = 2 + n + (2 if testa & 6 else 0)
                        try:
                            ricevi(corpo[2:2 + n].decode("utf-8"), corpo[inizio:])
                        except Exception as e:      # un messaggio strano non ferma l'ascolto
                            print("Zigbee2MQTT, messaggio non capito:", e, flush=True)
                if time.time() - battito > 30:
                    battito = time.time()
                    self.invia(b"\xc0\x00")
        finally:
            with self.scrivo:
                self.presa = None
            presa.close()


class Ponte:
    """Fa per i dispositivi di Zigbee2MQTT quello che Connessione fa per quelli Tuya."""

    def __init__(self):
        self.mqtt = Mqtt()
        self.online = False
        self.chiavetta = ""       # nome del gateway, quando si sa che chiavetta e
        self.chiesto_segnale = False    # last_seen: si chiede a Zigbee2MQTT una volta sola
        self.principale = {"id": "z2m"}
        self.comandi = self          # il resto del programma fa w.comandi.put((id, dp, valore))

    def put(self, comando):
        ident, dp, valore = comando
        info = (dispositivi.get(ident) or {}).get("z2m") or {}
        regola = (info.get("scrivi") or {}).get(str(dp))
        if not regola:
            return
        chiave, genere, extra = regola
        if genere == "sino":
            valore = extra[0] if valore else extra[1]
        elif genere == "numero":
            valore = valore / 10 ** extra
        try:
            self.mqtt.pubblica(f"{Z2M}{info['nome']}/set", {chiave: valore})
            riuscito = True
        except OSError as e:
            print("Comando Zigbee non inviato:", e, flush=True)
            riuscito = False
        if chiave.endswith("heating_setpoint"):
            inviati[ident] = {"gradi": valore, "quando": int(time.time()), "ok": riuscito, "argomento": f"{Z2M}{info['nome']}/set"}


inviati = {}        # id testina -> l'ultima temperatura spedita
voluto_testina = {} # id testina -> aperta o chiusa, come l'ha chiesto il termostato l'ultima volta
ponte = Ponte()


non_consegnati = {}   # id -> quando Zigbee2MQTT ha detto che un comando non e arrivato
RIPETI_PRESTO, RIPETI_VOLTE, RIPETI_POI = 20, 6, 120   # secondi, tentativi ravvicinati, poi


def nota_consegna(testo):
    trovato_errore = re.search(r"Publish 'set' '[^']*' to '(.+?)' failed", testo)
    if not trovato_errore:
        return
    nome = trovato_errore.group(1)
    for ident, d in list(dispositivi.items()):
        if (d.get("z2m") or {}).get("nome") == nome:
            non_consegnati[ident] = int(time.time())


def sblocca_testina(ident, aperta, forza=True):
    """Certe testine accettano i gradi ma non si muovono: spente, in boost o in comando diretto della valvola.
    Va fatto prima di mandare i gradi. forza=False: solo se la testina dice di essere bloccata, e non di continuo."""
    info = (dispositivi.get(ident) or {}).get("z2m")
    if not info:
        return
    voci = {c["k"]: c for c in info.get("altri", [])}
    detto = extra_z2m.get(ident, {})
    corpo = {}
    fermo = voci.get("heating_stop")
    if aperta and fermo and fermo["t"] == "sino" and detto.get("heating_stop", fermo["si"] if forza else None) == fermo["si"]:
        corpo["heating_stop"] = fermo["no"]
    modo = voci.get("system_mode")
    if modo:
        opzioni_modo, adesso = modo.get("opz", []), detto.get("system_mode")
        if "trv_mode" in voci and "auto" in opzioni_modo:
            # Eurotronic: off = chiusa, heat = boost tutta aperta, auto = segue i gradi
            if (aperta and adesso != "auto" and (forza or adesso)) or (not aperta and adesso == "heat"):
                corpo["system_mode"] = "auto"
        elif aperta and adesso == "off":
            buono = next((m for m in ("heat", "auto") if m in opzioni_modo), None)
            if buono:
                corpo["system_mode"] = buono
    if str(detto.get("trv_mode")) == "1":
        corpo["trv_mode"] = 2        # 1 = valvola comandata a mano: i gradi non contano
    if not corpo:
        return
    ultimo = comando_dato.get(f"{ident}:sblocco")
    volte = ultimo[2] if ultimo and ultimo[0] == corpo and not forza else 0
    if not forza and ultimo and ultimo[0] == corpo and time.time() - ultimo[1] < (RIPETI_PRESTO if volte < RIPETI_VOLTE else RIPETI_POI):
        return
    comando_dato[f"{ident}:sblocco"] = (corpo, time.time(), volte + 1)
    try:
        ponte.mqtt.pubblica(f"{Z2M}{info['nome']}/set", corpo)
        print(f"Testina {dispositivi[ident].get('name')}: {corpo}", flush=True)
    except OSError as e:
        print("Comando Zigbee non inviato:", e, flush=True)


def riprendi_valvole(zone):
    """L'utente ha cambiato il termostato: le prove a mano su quelle stanze finiscono subito."""
    for z in zone:
        for ident in list(z.get("testine", [])) + [r["id"] for r in z.get("rele", [])]:
            a_mano.pop(ident, None)
            voluto_testina.pop(ident, None)
            for chiave in [k for k in comando_dato if k.startswith(ident + ":")]:
                comando_dato.pop(chiave)


# nomi italiani dei comandi piu comuni; per gli altri resta quello dato da Zigbee2MQTT
NOMI_COMANDI = {"brightness": "Luminosità", "color_temp": "Tonalità del bianco", "color_temp_startup": "Bianco all'accensione",
                "color": "Colore", "white": "Bianco", "warm_white": "Bianco caldo", "cold_white": "Bianco freddo",
                "effect": "Effetto", "color_power_on_behavior": "Colore dopo un blackout", "do_not_disturb": "Non disturbare",
                "indicator_mode": "Spia del dispositivo", "backlight_mode": "Retroilluminazione", "sensitivity": "Sensibilità"}


def altri_comandi(esposti, gia_usati):
    """Tutto cio che il dispositivo lascia comandare e che non ha gia un posto nel pannello."""
    comandi = []

    def aggiungi(f, sopra=(), titolo=""):
        prop, genere = f.get("property"), f.get("type")
        if not prop or (not sopra and (prop in gia_usati or f.get("name") == "state")) or prop.startswith("identify"):
            return
        base = str(f.get("name") or prop)
        nome = NOMI_COMANDI.get("color" if base.startswith("color_") and genere == "composite" else base) \
            or str(f.get("label") or base.replace("_", " ").capitalize())
        if f.get("endpoint"):
            nome += f" ({str(f['endpoint']).replace('_', ' ')})"
        if titolo:
            nome = titolo if base == "state" else f"{titolo} · {nome}"
        if genere == "composite" and base not in ("color_xy", "color_hs"):
            for g in f.get("features") or []:           # un gruppo: ogni sua voce e un comando
                aggiungi(g, sopra + (prop,), nome)
            return
        chiave = ".".join(sopra + (prop,))
        c = {"k": chiave, "n": nome, "legge": bool(f.get("access", 0) & 4) and not sopra}
        if genere == "composite":
            c["t"], c["legge"] = "colore", False
        elif not f.get("access", 1) & 2:
            return
        elif genere == "binary":
            c.update(t="sino", si=f.get("value_on", "ON"), no=f.get("value_off", "OFF"))
        elif genere == "enum" and f.get("values"):
            c.update(t="scelta", opz=[str(v) for v in f["values"]])
        elif genere == "numeric":
            c.update(t="numero", min=f.get("value_min", 0), max=f.get("value_max", 1000 if "value_min" not in f else 65535),
                     passo=f.get("value_step", 1), unita=f.get("unit", ""))
        else:
            return
        if all(x["k"] != chiave for x in comandi):
            comandi.append(c)

    for f in esposti or []:
        if f.get("type") != "composite" and f.get("features"):   # luce, interruttore, ventola...: si guarda dentro
            for g in f["features"]:
                aggiungi(g)
        else:
            aggiungi(f)
    return comandi


def dentro(dati, chiave):
    """Il valore di "gruppo.voce" in un messaggio di Zigbee2MQTT."""
    for pezzo in chiave.split("."):
        dati = dati.get(pezzo) if isinstance(dati, dict) else None
    return dati


extra_z2m = {}      # id -> {proprieta: ultimo valore detto dal dispositivo}
disponibili = {}    # id -> "online"/"offline", se Zigbee2MQTT lo dice


def comandi_luce(d):
    """Per le luci colorate o regolabili: colore, luminosita e accensioni vanno sulla scheda."""
    altri = (d.get("z2m") or {}).get("altri", [])
    nome = lambda c: c["k"].lower()
    if not any(c["t"] == "colore" or (c["t"] == "numero" and "brightness" in nome(c)) for c in altri):
        return []
    scelti = [c for c in altri if c["t"] == "colore"
              or (c["t"] == "numero" and re.search(r"brightness|white|color_temp", nome(c)) and "startup" not in nome(c))
              or (c["t"] == "sino" and re.search(r"led|light|frame|state|white|indicator", nome(c)))]
    voci = []
    for c in scelti:
        voce = {"dp": "x:" + c["k"], "tipo": c["t"], "nome": c["n"], "valore": valore_comando(d, c["k"])}
        if c["t"] == "numero":
            voce.update(min=c["min"], max=c["max"], passo=c["passo"])
        voci.append(voce)
    return voci


def voci_comandi(d):
    voci = []
    for c in (d.get("z2m") or {}).get("altri", []):
        voce = {"dp": "x:" + c["k"], "codice": c["k"], "nome": c["n"], "aiuto": ""}
        if c["t"] == "sino":
            voce["tipo"] = "siono"
        elif c["t"] == "scelta":
            voce.update(tipo="scelta", opzioni=[[v, v.replace("_", " ")] for v in c["opz"]])
        elif c["t"] == "numero":
            voce.update(tipo="numero", min=c["min"], max=c["max"], passo=c["passo"], unita=c["unita"])
            if c["k"].startswith("color_temp"):
                voce["aiuto"] = "A sinistra più freddo, a destra più caldo"
            if c["k"] == "sensitivity" and c["max"] == 21:     # per il sensore 1 e la massima: il cursore e girato
                voce.update(inverso=True, aiuto="A destra più sensibile. Sposta il cursore, poi premi il tasto del sensore una volta al secondo per una decina di secondi")
        else:
            voce["tipo"] = "colore"
        voci.append(voce)
    return voci


FILE_LUCI = CARTELLA / "luci.json"       # com'era regolata ogni luce, per rimetterla cosi quando torna
luci_blocco = threading.RLock()
luci_ferme = {}         # id -> fino a quando non si impara: appena tornata racconta i valori di fabbrica
luci_in_ripristino = set()
luci_da_ridare = set()  # tornate da spente: la luminosita si ridà quando vengono accese
ATTESE_LUCE = (3, 9)    # secondi dopo il ritorno: primo invio, poi una ripetizione


def e_luce(d):
    return any(c["t"] == "colore" or (c["t"] == "numero" and c["k"].startswith("brightness"))
               for c in (d.get("z2m") or {}).get("altri", []))


def da_ricordare(chiave):
    return chiave.startswith(("brightness", "color")) and not any(x in chiave for x in (".", "startup", "power_on", "options"))


def scrivi_luce(ident, nuovi):
    with luci_blocco:
        tutte = leggi_json(FILE_LUCI, {})
        prima = tutte.get(ident, {})
        if any(prima.get(k) != v for k, v in nuovi.items()):
            tutte[ident] = {**prima, **nuovi}
            FILE_LUCI.write_text(json.dumps(tutte), encoding="utf-8")


def impara_luce(d, dati):
    """Da quello che la luce racconta di se."""
    ident = d["id"]
    if not e_luce(d) or time.time() < luci_ferme.get(ident, 0):
        return
    nuovi = {}
    for k, v in dati.items():
        if not da_ricordare(k) or v is None or (ident in luci_da_ridare and k.startswith("brightness")):
            continue
        if isinstance(v, dict):
            v = {x: v[x] for x in ("x", "y") if x in v} or {x: v[x] for x in ("hue", "saturation") if x in v}
            if len(v) < 2:
                continue
        nuovi[k] = v
    if nuovi:
        scrivi_luce(ident, nuovi)


def ricorda_scelta(d, c, valore):
    """Da quello che si sceglie nel pannello."""
    k = c["k"]
    if not e_luce(d) or not da_ricordare(k):
        return
    if c["t"] == "colore":
        nuovi = {k: {"hex": valore}, "hex:" + k: valore, "color_mode" + k[5:]: "xy"}
    else:
        nuovi = {k: valore}
        if k.startswith("color_temp"):
            nuovi["color_mode" + k[10:]] = "color_temp"
        if k.startswith("brightness"):
            luci_da_ridare.discard(d["id"])
    scrivi_luce(d["id"], nuovi)


def pacchetto_luce(ricordo, accesa):
    """Cosa rimandare: la luminosita (solo se accesa, altrimenti la accenderebbe) e il colore o il bianco, secondo l'ultimo usato."""
    corpo = {k: v for k, v in ricordo.items() if accesa and k.startswith("brightness")}
    code = {k[10:] if k.startswith(("color_temp", "color_mode")) else k[5:] for k in ricordo if k.startswith("color")}
    for s in code:
        colore, bianco = "color" + s, "color_temp" + s
        usa = bianco if bianco in ricordo and (ricordo.get("color_mode" + s) == "color_temp" or colore not in ricordo) else colore
        if usa in ricordo:
            corpo[usa] = ricordo[usa]
    return corpo


def luce_spenta(ident):
    accese = [v for dp, v in stati.get(ident, {}).get("dps", {}).items() if dp.isdigit() and int(dp) < 10 and isinstance(v, bool)]
    return bool(accese) and not any(accese)


def manda_luce(ident):
    d = dispositivi.get(ident)
    ricordo = leggi_json(FILE_LUCI, {}).get(ident)
    if not d or "z2m" not in d or not ricordo:
        return
    spenta = luce_spenta(ident)
    if spenta:
        luci_da_ridare.add(ident)
    else:
        luci_da_ridare.discard(ident)
    corpo = pacchetto_luce(ricordo, not spenta)
    if corpo:
        ponte.mqtt.pubblica(f"{Z2M}{d['z2m']['nome']}/set", corpo)


def ridai_luce(ident, prima=0):
    """La luce e appena tornata: le si rimandano le regolazioni che aveva."""
    d = dispositivi.get(ident)
    if not d or not e_luce(d) or ident not in leggi_json(FILE_LUCI, {}):
        return
    primo, secondo = ATTESE_LUCE
    with luci_blocco:
        luci_ferme[ident] = time.time() + prima + primo + secondo + 3
        if ident in luci_in_ripristino:
            return
        luci_in_ripristino.add(ident)

    def giro():
        try:
            time.sleep(prima + primo / 2)
            ponte.mqtt.pubblica(f"{Z2M}{d['z2m']['nome']}/get", {"state": ""})      # e accesa o spenta?
            time.sleep(primo / 2)
            manda_luce(ident)
            time.sleep(secondo)
            manda_luce(ident)
        except OSError as e:
            print("Luce non ripristinata:", e, flush=True)
        finally:
            luci_in_ripristino.discard(ident)

    threading.Thread(target=giro, daemon=True).start()


def valore_comando(d, k):
    c = next(c for c in d["z2m"]["altri"] if c["k"] == k)
    v = extra_z2m.get(d["id"], {}).get(k)
    if v is None and da_ricordare(k):
        v = leggi_json(FILE_LUCI, {}).get(d["id"], {}).get("hex:" + k if c["t"] == "colore" else k)
    if v is None:
        return None
    if c["t"] == "sino":
        return v == c["si"]
    if c["t"] == "colore":          # lo si puo rileggere solo se lo abbiamo scelto da qui
        return v if isinstance(v, str) else None
    return v if c["t"] == "numero" else str(v)


def manda_comando_extra(d, k, valore):
    c = next(c for c in d["z2m"]["altri"] if c["k"] == k)
    if c["t"] == "sino" and isinstance(valore, bool):
        dato = c["si"] if valore else c["no"]
    elif c["t"] == "scelta" and valore in c["opz"]:
        dato = valore
    elif c["t"] == "numero" and type(valore) in (int, float) and c["min"] <= valore <= c["max"]:
        dato = valore
    elif c["t"] == "colore" and isinstance(valore, str) and re.fullmatch(r"#[0-9a-fA-F]{6}", valore):
        dato = {"hex": valore}
    else:
        raise HTTPException(400, "valore non valido")
    try:
        corpo = dato
        for pezzo in reversed(k.split(".")):
            corpo = {pezzo: corpo}
        ponte.mqtt.pubblica(f"{Z2M}{d['z2m']['nome']}/set", corpo)
    except OSError:
        raise HTTPException(409, "Zigbee2MQTT non risponde")
    extra_z2m.setdefault(d["id"], {})[k] = valore if c["t"] == "colore" else dato
    ricorda_scelta(d, c, valore if c["t"] == "colore" else dato)


def riga_z2m(x):
    """Trasforma un dispositivo di bridge/devices in una riga del pannello."""
    definizione = x.get("definition") or {}
    foglie = []

    def scendi(voci):
        for v in voci or []:
            if v.get("type") == "composite":
                continue            # i gruppi hanno i loro comandi a parte (altri_comandi)
            if v.get("features"):
                scendi(v["features"])
            elif v.get("property"):
                foglie.append(v)
    scendi(definizione.get("exposes"))
    mappa, leggi, scrivi = {}, {}, {}
    prese = 0

    def voce(dp, codice, genere, valori=None):
        mappa[str(dp)] = {"code": codice, "type": genere, "values": valori or {}}

    for f in foglie:
        chiave, nome = f["property"], f.get("name")
        comandabile = bool(f.get("access", 1) & 2)
        if nome == "state" and f.get("type") == "binary":
            prese += 1
            voce(prese, f"switch_{prese}", "Boolean")
            si, no = f.get("value_on", "ON"), f.get("value_off", "OFF")
            leggi[chiave] = [str(prese), "uguale", si]
            scrivi[str(prese)] = [chiave, "sino", [si, no]]
        elif chiave in Z2M_NUMERI and f.get("type") == "numeric":
            dp, codice, scala = Z2M_NUMERI[chiave]
            if chiave == "voltage" and f.get("unit") != "V":
                continue            # la tensione della pila non e quella di rete
            valori = {"scale": scala}
            if codice == "temp_set":
                valori.update(min=round(f.get("value_min", 5) * 10), max=round(f.get("value_max", 30) * 10),
                              step=max(1, round(f.get("value_step", 0.5) * 10)))
                scrivi[str(dp)] = [chiave, "numero", scala]
            voce(dp, codice, "Integer", valori)
            leggi[chiave] = [str(dp), "numero", 1000 if chiave == "current" else 10 ** scala]
        elif chiave in Z2M_SINO:
            dp, codice, si, no = Z2M_SINO[chiave]
            voce(dp, codice, "Boolean" if isinstance(si, bool) else "Enum")
            leggi[chiave] = [str(dp), "sino", [si, no]]
        elif chiave == "action" and {"single", "double", "hold", "long"} & set(f.get("values") or []):
            voce(129, "button_action", "Enum", {"range": [v for v in f["values"] if v in PRESSIONI]})
        elif chiave == "power_on_behavior" and comandabile:
            voce(130, "relay_status", "Enum", {"range": f.get("values") or []})
            leggi[chiave] = ["130", "testo", None]
            scrivi["130"] = [chiave, "testo", None]
        elif chiave == "motion_timeout" and comandabile:
            voce(133, "motion_timeout", "Integer")
            leggi[chiave] = ["133", "numero", 1]
            scrivi["133"] = [chiave, "numero", 0]
        elif chiave == "child_lock" and comandabile:
            si, no = f.get("value_on", "LOCK"), f.get("value_off", "UNLOCK")
            voce(131, "child_lock", "Boolean")
            leggi[chiave] = ["131", "uguale", si]
            scrivi["131"] = [chiave, "sino", [si, no]]
    if "temp_set" in {v["code"] for v in mappa.values()}:       # testina: il modo manuale si chiama preset
        preset = next((f for f in foglie if f["property"] == "preset" and "manual" in (f.get("values") or [])), None)
        if preset:
            voce(132, "mode", "Enum", {"range": preset["values"]})
            leggi["preset"] = ["132", "testo", None]
            scrivi["132"] = ["preset", "testo", None]
        for f in foglie:                # aperta o chiusa, secondo la testina
            if f["property"] == "valve_position" and any(x["property"] == "pi_heating_demand" for x in foglie):
                continue            # li e un comando a mano da 0 a 255, non quanto e aperta adesso
            if f["property"] in Z2M_RISCONTRO:
                dp, codice = Z2M_RISCONTRO[f["property"]]
                numero = codice == "valve_percent"
                voce(dp, codice, "Integer" if numero else "Enum")
                leggi[f["property"]] = [str(dp), "numero" if numero else "testo", 1 if numero else None]

    ieee, amichevole = x["ieee_address"], x.get("friendly_name") or x["ieee_address"]
    nome = amichevole
    if nome == ieee:        # senza nome: meglio il modello di una sigla
        nome = f"{definizione.get('vendor', 'Zigbee')} {definizione.get('model', ieee[-4:])}".strip()
    codici = {v["code"] for v in mappa.values()}
    return {"id": f"z2m-{ieee}", "name": nome, "sub": True, "node_id": ieee,
            "category": "mcs" if "doorcontact_state" in codici else "", "mapping": mappa,
            "z2m": {"nome": amichevole, "leggi": leggi, "scrivi": scrivi,
                    "colpi": "vibration" in leggi and any(f["property"] == "action" for f in foglie),
                    "altri": altri_comandi(definizione.get("exposes"),   # quelli del riscontro, se regolabili, restano comandi
                                           (set(leggi) - set(Z2M_RISCONTRO)) | {r[0] for r in scrivi.values()} | {"linkquality"}),
                    "rete_elettrica": x.get("power_source") != "Battery",
                    "cadenza_fissa": str(x.get("model_id") or "").startswith("lumi."),
                    "ripetitore": x.get("type") == "Router"}}


def nome_chiavetta(tipo=None):
    """Il nome del gateway, dal tipo di chiavetta che Zigbee2MQTT dichiara in bridge/info."""
    modelli = {"conbee2": "ConBee II", "conbee3": "ConBee III", "conbee/raspbee": "ConBee"}
    if tipo is None:
        vecchio = righe_z2m().get(COORDINATORE, {}).get("name", "")
        return vecchio if vecchio.startswith("Gateway Zigbee") else "Gateway Zigbee (chiavetta USB)"
    modello = next((n for k, n in modelli.items() if str(tipo).lower().startswith(k)), "(chiavetta USB)")
    return f"Gateway Zigbee {modello}"


# ---------------------------------------------------------------- energia: contatori Shelly e storico
FILE_CONSUMI = CARTELLA / "consumi.db"     # quanto si e consumato, ora per ora e pinza per pinza
FILE_ENERGIA = CARTELLA / "energia.json"   # nomi dati alle pinze e prezzo del kWh
ORA = 3600
energia_blocco = threading.RLock()
RESO = 100               # l'energia in senso contrario si salva come canale + 100
adesso_energia = {}      # (id, canale) -> ultimi watt e volt
contatori_ultimi = {}    # (id, canale) -> (totale in Wh segnato dal contatore, quando)
da_scrivere = {}         # (id, canale, inizio dell'ora) -> Wh non ancora su disco
energia_stato = {"in_corso": False, "messaggio": "", "errore": False, "scritto": 0}
da_recuperare = set()    # Shelly di cui va ripreso lo storico
MESI = ("gennaio", "febbraio", "marzo", "aprile", "maggio", "giugno", "luglio", "agosto", "settembre",
        "ottobre", "novembre", "dicembre")
GIORNI_BREVI = ("lun", "mar", "mer", "gio", "ven", "sab", "dom")


def archivio():
    db = sqlite3.connect(FILE_CONSUMI, timeout=15)
    db.execute("CREATE TABLE IF NOT EXISTS ore (id TEXT, canale INTEGER, ora INTEGER, wh REAL, PRIMARY KEY (id, canale, ora))")
    db.execute("CREATE TABLE IF NOT EXISTS ultimi (id TEXT, canale INTEGER, totale REAL, quando REAL, PRIMARY KEY (id, canale))")
    return db


def salva_consumi():
    """Scrive su disco quello che si e accumulato: insieme i consumi e l'ultimo numero dei contatori."""
    with energia_blocco:
        if not contatori_ultimi and not da_scrivere:
            return
        with contextlib.closing(archivio()) as db, db:
            db.executemany("INSERT INTO ore VALUES (?,?,?,?) ON CONFLICT(id,canale,ora) DO UPDATE SET wh = wh + excluded.wh",
                           [(*k, v) for k, v in da_scrivere.items()])
            db.executemany("INSERT INTO ultimi VALUES (?,?,?,?) ON CONFLICT(id,canale) DO UPDATE SET totale=excluded.totale, quando=excluded.quando",
                           [(*k, *v) for k, v in contatori_ultimi.items()])
        da_scrivere.clear()
        energia_stato["scritto"] = time.time()


def registra_contatori(ident, contatori, ora=None):
    """Il consumo e la differenza fra due letture del contatore che sta dentro lo Shelly."""
    ora = ora or time.time()
    buco = False
    with energia_blocco:
        letture_ora = []
        for c in contatori:
            adesso_energia[(ident, c["canale"])] = {"watt": c["watt"], "volt": c["volt"], "ora": ora}
            letture_ora += [((ident, c["canale"]), c["wh"]), ((ident, c["canale"] + RESO), c.get("reso"))]
        for k, totale in letture_ora:
            if totale is None:
                continue
            prima = contatori_ultimi.get(k)
            if prima is None:
                with contextlib.closing(archivio()) as db:
                    prima = db.execute("SELECT totale, quando FROM ultimi WHERE id=? AND canale=?", k).fetchone()
                buco = buco or not prima             # pinza mai vista
            if prima and totale == 0 < prima[0]:     # lettura a vuoto
                continue
            contatori_ultimi[k] = (totale, ora)
            if not prima:
                continue
            delta, passati = totale - prima[0], ora - prima[1]
            buco = buco or passati > 2 * ORA         # il sistema e stato spento
            if delta <= 0 or delta > 30000 * max(1, passati / ORA):     # contatore azzerato, o numero impossibile
                continue
            if passati <= 900:
                pezzi = [(int(ora // ORA) * ORA, delta)]
            else:                                    # si spalma sulle ore passate
                pezzi, t = [], prima[1]
                while t < ora:
                    inizio = int(t // ORA) * ORA
                    fine = min(ora, inizio + ORA)
                    pezzi.append((inizio, delta * (fine - t) / passati))
                    t = fine
            for inizio, wh in pezzi:
                da_scrivere[(*k, inizio)] = da_scrivere.get((*k, inizio), 0) + wh
        if buco or ora - energia_stato["scritto"] >= 60:
            salva_consumi()
    if buco:
        recupera_storico([ident])


def testo_da_shelly(ip, percorso):
    with _senza_proxy.open(f"http://{ip}{percorso}", timeout=120) as r:
        return r.read(20_000_000).decode("utf-8", "replace")


def storico_shelly(ip, gen, canale, tipo, reso=False):
    """Lo storico che lo Shelly tiene nella sua memoria: {inizio dell'ora: Wh}."""
    if gen < 2:
        percorso, colonna = f"/emeter/{canale}/em_data.csv", None
    elif tipo == "em":
        percorso, colonna = "/emdata/0/data.csv?add_keys=true", "abc"[canale] + ("_total_act_ret_energy" if reso else "_total_act_energy")
    else:
        percorso, colonna = f"/em1data/{canale}/data.csv?add_keys=true", "total_act_ret_energy" if reso else "total_act_energy"
    righe = csv.reader(io.StringIO(testo_da_shelly(ip, percorso)))
    testa = [x.strip().lower() for x in next(righe, [])]
    quando = next((i for i, x in enumerate(testa) if "date" in x or "time" in x), None)
    if colonna:
        dove = testa.index(colonna) if colonna in testa else None
    else:
        dove = next((i for i, x in enumerate(testa) if (("returned energy" in x) if reso else ("active energy" in x and "return" not in x))), None)
    if reso and dove is None:
        return {}
    if quando is None or dove is None:
        raise ValueError("lo Shelly non ha dato uno storico leggibile")
    per = 1000 if "kwh" in testa[dove] else 1
    ore = {}
    for r in righe:
        try:
            t = r[quando].strip()
            t = int(float(t)) if re.fullmatch(r"\d+(\.\d+)?", t) else calendar.timegm(time.strptime(t[:16], "%Y-%m-%d %H:%M"))
            wh = float(r[dove]) * per
        except (ValueError, IndexError):
            continue
        if wh >= 0:
            ore[t // ORA * ORA] = ore.get(t // ORA * ORA, 0) + wh
    if any(v > 50000 for v in ore.values()):
        raise ValueError("lo storico dello Shelly ha numeri impossibili: non lo uso")
    return ore


def unisci_storico(chiave, ore):
    """Nelle ore intere comanda lo Shelly; alle estremita resta il numero piu grande."""
    adesso_ora = int(time.time() // ORA) * ORA
    ore = {h: v for h, v in ore.items() if 1_500_000_000 < h <= adesso_ora}
    if not ore:
        return 0
    bordi = {min(ore), max(ore), adesso_ora}
    with energia_blocco:
        salva_consumi()
        with contextlib.closing(archivio()) as db, db:
            for h, v in ore.items():
                nuovo = "MAX(wh, excluded.wh)" if h in bordi else "excluded.wh"
                db.execute(f"INSERT INTO ore VALUES (?,?,?,?) ON CONFLICT(id,canale,ora) DO UPDATE SET wh = {nuovo}", (*chiave, h, v))
    return len(ore)


def giro_recupero():
    riuscite, errore = 0, ""
    try:
        while True:
            with energia_blocco:
                if not da_recuperare:
                    energia_stato["in_corso"] = False
                    break
                ident = da_recuperare.pop()
            riga = righe_shelly().get(ident)
            if not riga:
                continue
            ip, gen = riga["shelly"]["ip"], riga["shelly"]["gen"]
            try:
                for c in stato_shelly(ip, gen)[1]:
                    riuscite += unisci_storico((ident, c["canale"]), storico_shelly(ip, gen, c["canale"], c["tipo"]))
                    if c.get("reso") is not None:
                        unisci_storico((ident, c["canale"] + RESO), storico_shelly(ip, gen, c["canale"], c["tipo"], True))
            except (OSError, ValueError) as e:
                errore = str(e)
    except Exception as e:
        print("Errore nel recupero dello storico:", repr(e), flush=True)
        errore, energia_stato["in_corso"] = "errore imprevisto", False
    energia_stato.update(errore=bool(errore), messaggio=f"Storico non recuperato: {errore}" if errore
                         else f"Storico dello Shelly recuperato ({riuscite} ore di misure)." if riuscite else "Lo Shelly non ha ancora uno storico.")


def recupera_storico(elenco):
    with energia_blocco:
        da_recuperare.update(elenco)
        if energia_stato["in_corso"] or not da_recuperare:
            return
        energia_stato.update(in_corso=True, errore=False, messaggio="Recupero lo storico dallo Shelly...")
    threading.Thread(target=giro_recupero, daemon=True).start()


def canali_energia():
    """Le pinze dei contatori presenti, con il nome scelto."""
    conf = leggi_json(FILE_ENERGIA, {})
    nomi, tipi = conf.get("nomi", {}), conf.get("tipi", {})
    with energia_blocco:
        chiavi = set(adesso_energia)
        with contextlib.closing(archivio()) as db:
            chiavi |= {tuple(r) for r in db.execute("SELECT id, canale FROM ultimi WHERE canale < ?", (RESO,))}
    chiavi = sorted(k for k in chiavi if k[0] in dispositivi)
    piu_di_uno = len({k[0] for k in chiavi}) > 1
    elenco = []
    for ident, canale in chiavi:
        base = f"Canale {canale + 1}"
        if piu_di_uno:
            base = f"{dispositivi[ident].get('name', 'Shelly')} · {base.lower()}"
        fv = tipi.get(f"{ident}:{canale}") == "fv"
        elenco.append({"k": f"{ident}:{canale}", "chiave": (ident, canale), "nome": nomi.get(f"{ident}:{canale}") or base,
                       "fv": fv, "fonte": fonte_fv(ident, canale) if fv else (ident, canale)})
    return elenco


def fonte_fv(ident, canale):
    """La pinza del fotovoltaico puo essere girata in un verso o nell'altro: vale il contatore che ha contato di piu."""
    with energia_blocco:
        with contextlib.closing(archivio()) as db:
            somme = dict(db.execute("SELECT canale, SUM(wh) FROM ore WHERE id=? AND canale IN (?,?) GROUP BY canale",
                                    (ident, canale, canale + RESO)))
        for k, v in da_scrivere.items():
            if k[0] == ident and k[1] in (canale, canale + RESO):
                somme[k[1]] = somme.get(k[1], 0) + v
    return (ident, canale + RESO) if somme.get(canale + RESO, 0) > somme.get(canale, 0) else (ident, canale)


def periodo_energia(periodo, indietro=0):
    """(primo giorno, giorno dopo l'ultimo, titolo, etichette, in quale colonna va un'ora)."""
    oggi, indietro = datetime.date.today(), min(1200, max(0, indietro))
    un_giorno = datetime.timedelta(days=1)
    if periodo == "settimana":
        a = oggi - datetime.timedelta(days=oggi.weekday() + 7 * indietro)
        b = a + 7 * un_giorno
        u = b - un_giorno
        titolo = f"{a.day} {MESI[a.month - 1][:3]} – {u.day} {MESI[u.month - 1][:3]} {u.year}"
        return a, b, titolo, list(GIORNI_BREVI), lambda t: t.tm_wday
    if periodo == "mese":
        anno, mese = divmod(oggi.year * 12 + oggi.month - 1 - indietro, 12)
        a = datetime.date(anno, mese + 1, 1)
        b = datetime.date(anno + (mese == 11), (mese + 1) % 12 + 1, 1)
        return a, b, f"{MESI[mese]} {anno}", [str(i + 1) for i in range((b - a).days)], lambda t: t.tm_mday - 1
    if periodo == "anno":
        anno = max(2000, oggi.year - indietro)
        return datetime.date(anno, 1, 1), datetime.date(anno + 1, 1, 1), str(anno), [m[:3] for m in MESI], lambda t: t.tm_mon - 1
    g = oggi - indietro * un_giorno
    titolo = f"{'Oggi, ' if not indietro else ''}{GIORNI_BREVI[g.weekday()]} {g.day} {MESI[g.month - 1]} {g.year}"
    return g, g + un_giorno, titolo, [str(h) for h in range(24)], lambda t: t.tm_hour


def ore_tra(a, b):
    """{(id, canale, inizio dell'ora): Wh} fra due istanti, compreso quello non ancora su disco."""
    with energia_blocco:
        with contextlib.closing(archivio()) as db:
            dati = {(r[0], r[1], r[2]): r[3] for r in db.execute("SELECT * FROM ore WHERE ora >= ? AND ora < ?", (a, b))}
        for k, v in da_scrivere.items():
            if a <= k[2] < b:
                dati[k] = dati.get(k, 0) + v
    return dati


def grafico_energia(periodo, indietro, canali):
    a, b, titolo, etichette, colonna = periodo_energia(periodo, indietro)
    serie = {c["fonte"]: [0.0] * len(etichette) for c in canali}
    for (ident, canale, h), wh in ore_tra(time.mktime(a.timetuple()), time.mktime(b.timetuple())).items():
        if (ident, canale) in serie:
            serie[(ident, canale)][colonna(time.localtime(h))] += wh / 1000
    return {"titolo": titolo, "etichette": etichette, "serie": [[round(x, 3) for x in serie[c["fonte"]]] for c in canali]}


def totali_energia(periodo):
    """{(id, contatore): kWh} del periodo in corso."""
    a, b = (time.mktime(x.timetuple()) for x in periodo_energia(periodo)[:2])
    with energia_blocco:
        with contextlib.closing(archivio()) as db:
            somme = {(r[0], r[1]): r[2] for r in db.execute("SELECT id, canale, SUM(wh) FROM ore WHERE ora >= ? AND ora < ? GROUP BY id, canale", (a, b))}
        for k, v in da_scrivere.items():
            if a <= k[2] < b:
                somme[k[:2]] = somme.get(k[:2], 0) + v
    return {k: v / 1000 for k, v in somme.items()}


def prezzo_kwh(chiave="prezzo"):
    p = leggi_json(FILE_ENERGIA, {}).get(chiave)
    return p if isinstance(p, (int, float)) and p > 0 else None


def prezzi_energia():
    return prezzo_kwh(), prezzo_kwh("prezzo_fv")


def nel_foglio(testo):
    """Un nome che comincia come una formula non deve diventarlo nel foglio di calcolo."""
    return "'" + testo if testo[:1] in "=+-@" else testo


def csv_consumi(periodo, indietro=0):
    """Il registro dei consumi, un'ora per riga, da aprire con Excel o simili."""
    canali, (prezzo, prezzo_fv) = canali_energia(), prezzi_energia()
    if periodo == "tutto":
        a, b = 0, 2 ** 40
    else:
        primo, dopo = periodo_energia(periodo, indietro)[:2]
        a, b = time.mktime(primo.timetuple()), time.mktime(dopo.timetuple())
    dati = ore_tra(a, b)
    uscita = io.StringIO()
    foglio = csv.writer(uscita, delimiter=";")
    solare = any(c["fv"] for c in canali)
    foglio.writerow(["Data", "Ora"] + [nel_foglio(c["nome"]) + " (kWh)" for c in canali] + ["Totale (kWh)"] + (["Costo (€)"] if prezzo else [])
                    + (["Fotovoltaico (kWh)"] + (["Valore fotovoltaico (€)"] if prezzo_fv else []) if solare else []))
    numero = lambda v, n=3: f"{v:.{n}f}".replace(".", ",")
    chiavi = {c["fonte"] for c in canali}
    for h in sorted({k[2] for k in dati if k[:2] in chiavi}):
        t = time.localtime(h)
        valori = [dati.get((*c["fonte"], h), 0) / 1000 for c in canali]
        usati = sum(v for c, v in zip(canali, valori) if not c["fv"])
        fatti = sum(v for c, v in zip(canali, valori) if c["fv"])
        foglio.writerow([time.strftime("%d/%m/%Y", t), time.strftime("%H:%M", t)] + [numero(v) for v in valori]
                        + [numero(usati)] + ([numero(usati * prezzo, 4)] if prezzo else [])
                        + ([numero(fatti)] + ([numero(fatti * prezzo_fv, 4)] if prezzo_fv else []) if solare else []))
    return "\ufeff" + uscita.getvalue()


# ---------------------------------------------------------------- email
FILE_EMAIL = CARTELLA / "email.json"      # server di posta: la password resta qui, non va mai nel browser
RIEPILOGHI = ("mai", "giorno", "settimana", "mese")


def invia_email(oggetto, testo, allegato=None, nome_file=""):
    conf = leggi_json(FILE_EMAIL, {})
    if not conf.get("server"):
        raise RuntimeError("Configura prima l'email in Impostazioni, Notifiche")
    m = EmailMessage()
    m["Subject"], m["To"] = " ".join(oggetto.split()), conf["a"]
    m["From"] = conf["utente"] if "@" in conf["utente"] else conf["a"].split(",")[0].strip()
    m.set_content(testo)
    if isinstance(allegato, bytes):
        m.add_attachment(allegato, maintype="application", subtype="octet-stream", filename=nome_file)
    elif allegato is not None:
        m.add_attachment(allegato.encode("utf-8"), maintype="text", subtype="csv", filename=nome_file)
    contesto = ssl.create_default_context()      # controlla il certificato del server
    try:
        if conf["sicurezza"] == "ssl":
            posta = smtplib.SMTP_SSL(conf["server"], conf["porta"], timeout=30, context=contesto)
        else:
            posta = smtplib.SMTP(conf["server"], conf["porta"], timeout=30)
        with posta:
            if conf["sicurezza"] != "ssl":
                posta.starttls(context=contesto)
            posta.login(conf["utente"], conf["password"])
            posta.send_message(m)
    except smtplib.SMTPAuthenticationError:
        raise RuntimeError("Il server non accetta email e password. Con Gmail serve la «password per le app».")
    except (smtplib.SMTPException, OSError, ValueError) as e:
        raise RuntimeError(f"Invio non riuscito: {e}")


def manda_consumi(periodo, indietro):
    canali = canali_energia()
    if not canali:
        raise RuntimeError("Non ci sono ancora consumi da inviare")
    g, (prezzo, prezzo_fv) = grafico_energia(periodo, indietro, canali), prezzi_energia()

    def scritta(nome, kwh, costa):
        return f"{nome}: " + f"{kwh:.2f} kWh".replace(".", ",") + (f" ({kwh * costa:.2f} €)".replace(".", ",") if costa else "")

    righe, usati, fatti = [f"Energia: {g['titolo']}", ""], 0, None
    for c, serie in zip(canali, g["serie"]):
        kwh = sum(serie)
        if c["fv"]:
            fatti = (fatti or 0) + kwh
        else:
            usati += kwh
        righe.append(scritta(c["nome"] + (" (fotovoltaico)" if c["fv"] else ""), kwh, prezzo_fv if c["fv"] else prezzo))
    righe += ["", scritta("Totale consumato", usati, prezzo)]
    if fatti is not None:
        righe.append(scritta("Prodotto dal fotovoltaico", fatti, prezzo_fv))
    righe += ["", "In allegato il dettaglio ora per ora."]
    primo = periodo_energia(periodo, indietro)[0]
    invia_email(f"{nome_pannello()}: consumi {g['titolo']}", "\n".join(righe), csv_consumi(periodo, indietro), f"consumi-{periodo}-{primo}.csv")


def giro_email(ritenta, adesso_ora=None):
    """Il riepilogo automatico: dalle 8 del mattino, per il periodo appena finito, una volta sola."""
    conf = leggi_json(FILE_EMAIL, {})
    quale = conf.get("riepilogo")
    if quale not in RIEPILOGHI[1:] or (time.localtime(adesso_ora).tm_hour < 8):
        return
    sigla = f"{quale}:{periodo_energia(quale, 1)[0]}"
    if conf.get("ultimo") == sigla or time.time() < ritenta.get("fino", 0):
        return
    try:
        manda_consumi(quale, 1)
    except RuntimeError as e:
        ritenta["fino"] = time.time() + 1800
        if ritenta.get("sigla") != sigla:
            ritenta["sigla"] = sigla
            annota("avvisi", f"Email dei consumi non inviata: {e}")
        return
    conf = leggi_json(FILE_EMAIL, {})
    if conf:
        scrivi_riservato(FILE_EMAIL, dict(conf, ultimo=sigla))
    annota("avvisi", "Email dei consumi inviata")


def segui_email():
    ritenta = {}
    while True:
        time.sleep(60)
        try:
            giro_email(ritenta)
        except Exception as e:
            print("Errore nell'email dei consumi:", repr(e), flush=True)


# ---------------------------------------------------------------- Shelly (Wi-Fi, comandati dalla rete di casa)
FILE_SHELLY = CARTELLA / "shelly.json"
SHELLY_AP = "192.168.33.1"          # indirizzo di uno Shelly nuovo sulla sua rete
shelly_stato = {"in_corso": False, "messaggio": "", "errore": False, "trovati": [], "nuovi": [], "reti": [], "wifi": True}
shelly_blocco = threading.Lock()
_senza_proxy = urllib.request.build_opener(urllib.request.ProxyHandler({}))


def righe_shelly():
    return {d["id"]: d for d in leggi_json(FILE_SHELLY, []) if d.get("id")}


def chiama_shelly(ip, percorso, attesa=3, corpo=None):
    dati = None if corpo is None else json.dumps(corpo).encode()
    with _senza_proxy.open(urllib.request.Request(f"http://{ip}{percorso}", data=dati), timeout=attesa) as r:
        return json.loads(r.read(100000) or b"{}")


def chi_e_shelly(ip, attesa=1.5):
    """Le prime notizie (vanno per tutte le generazioni), oppure None se li non c'e uno Shelly."""
    try:
        x = chiama_shelly(ip, "/shelly", attesa)
    except (OSError, ValueError):
        return None
    if not isinstance(x, dict) or not x.get("mac") or not ("gen" in x or "type" in x):
        return None
    gen = int(x.get("gen") or 1)
    modello = str(x.get("app") or x.get("model") or x.get("type") or "")
    mac = re.sub(r"[^0-9a-f]", "", str(x["mac"]).lower())
    return {"ip": ip, "mac": mac, "gen": gen, "modello": modello, "nome": str(x.get("name") or f"Shelly {modello} {mac[-4:]}").strip()[:40],
            "protetto": bool(x.get("auth_en") or x.get("auth"))}


def stato_shelly(ip, gen):
    """(uscite, pinze): per ogni uscita (acceso, watt, volt, ampere); per ogni pinza watt, volt e contatore."""
    numero = lambda v: v if isinstance(v, (int, float)) and not isinstance(v, bool) else None
    pinza = lambda canale, tipo, watt, volt, wh, reso=None: {"canale": canale, "tipo": tipo, "watt": numero(watt),
                                                             "volt": numero(volt), "wh": numero(wh), "reso": numero(reso)}
    if gen >= 2:
        x = chiama_shelly(ip, "/rpc/Shelly.GetStatus")
        chiavi = sorted((k for k in x if re.fullmatch(r"switch:\d+", k)), key=lambda k: int(k[7:]))
        uscite = [(bool(x[k].get("output")), x[k].get("apower"), x[k].get("voltage"), x[k].get("current")) for k in chiavi]
        pinze = []
        for k in sorted((k for k in x if re.fullmatch(r"em1:\d+", k)), key=lambda k: int(k[4:])):
            n = int(k[4:])
            conta = x.get(f"em1data:{n}") or {}
            pinze.append(pinza(n, "em1", x[k].get("act_power"), x[k].get("voltage"), conta.get("total_act_energy"), conta.get("total_act_ret_energy")))
        if isinstance(x.get("em:0"), dict):            # trifase
            dati = x.get("emdata:0") or {}
            for n, f in enumerate("abc"):
                pinze.append(pinza(n, "em", x["em:0"].get(f"{f}_act_power"), x["em:0"].get(f"{f}_voltage"), dati.get(f"{f}_total_act_energy"),
                                   dati.get(f"{f}_total_act_ret_energy")))
        return uscite, pinze
    x = chiama_shelly(ip, "/status")
    misure = x.get("meters") or []
    uscite = [(bool(r.get("ison")), misure[n].get("power") if n < len(misure) else None, None, None)
              for n, r in enumerate(x.get("relays") or [])]
    pinze = [pinza(n, "gen1", e.get("power"), e.get("voltage"), e.get("total"), e.get("total_returned")) if e.get("is_valid", True)
             else pinza(n, "gen1", None, None, None) for n, e in enumerate(x.get("emeters") or [])]
    return uscite, pinze


class Shelly(threading.Thread):
    """Fa per gli Shelly quello che Connessione fa per i Tuya: legge lo stato e manda i comandi."""

    def __init__(self):
        super().__init__(daemon=True)
        self.principale = {"id": "shelly"}
        self.comandi = queue.Queue()
        self.cercato = 0

    def aggiorna(self, ident, riga):
        try:
            uscite, pinze = stato_shelly(riga["shelly"]["ip"], riga["shelly"]["gen"])
        except (OSError, ValueError):
            aggiorna_stato(ident, {"Err": "1", "Error": "Non risponde: controlla che sia alimentato"})
            return False
        dps = {}
        for n, (acceso, watt, volt, ampere) in enumerate(uscite):
            dps[str(n + 1)] = acceso
            if n == 0:
                for dp, valore, per in (("19", watt, 10), ("20", volt, 10), ("18", ampere, 1000)):
                    if isinstance(valore, (int, float)):
                        dps[dp] = round(valore * per)
        if pinze:
            try:
                registra_contatori(ident, pinze)
            except sqlite3.Error as e:
                print("Consumi non salvati:", e, flush=True)
            watt = [c["watt"] for c in pinze if c["watt"] is not None]
            volt = next((c["volt"] for c in pinze if c["volt"] is not None), None)
            if watt:
                dps["19"] = round(sum(watt) * 10)     # sulla scheda: la potenza di tutte le pinze
            if volt is not None:
                dps["20"] = round(volt * 10)
        aggiorna_stato(ident, {"dps": dps})
        return True

    def comando(self, ident, dp, valore):
        riga = righe_shelly().get(ident)
        if not riga:
            return
        uscita, ip = int(dp) - 1, riga["shelly"]["ip"]
        try:
            if riga["shelly"]["gen"] >= 2:
                chiama_shelly(ip, f"/rpc/Switch.Set?id={uscita}&on={'true' if valore else 'false'}")
            else:
                chiama_shelly(ip, f"/relay/{uscita}?turn={'on' if valore else 'off'}")
        except (OSError, ValueError) as e:
            print("Comando Shelly non inviato:", e, flush=True)
        self.aggiorna(ident, riga)

    def run(self):
        while True:
            try:
                righe = righe_shelly()
                muti = [i for i, r in righe.items() if not self.aggiorna(i, r)]
                if muti and time.time() - self.cercato > 120:       # forse il router gli ha cambiato indirizzo
                    self.cercato = time.time()
                    ritrova_shelly(muti)
                fine = time.time() + 3
                while time.time() < fine:
                    try:
                        self.comando(*self.comandi.get(timeout=max(.05, fine - time.time())))
                    except queue.Empty:
                        pass
            except Exception as e:
                print("Errore con gli Shelly:", repr(e), flush=True)
                time.sleep(5)


shelly = Shelly()


def indirizzi_lan():
    ip = salute()["ip"]
    return [f"{ip.rsplit('.', 1)[0]}.{n}" for n in range(1, 255)] if ip else []


def cerca_in_rete():
    with concurrent.futures.ThreadPoolExecutor(64) as gruppo:
        return [x for x in gruppo.map(chi_e_shelly, indirizzi_lan()) if x]


def ritrova_shelly(muti):
    righe = righe_shelly()
    for x in cerca_in_rete():
        ident = "shelly-" + x["mac"]
        if ident in muti and righe.get(ident, {}).get("shelly", {}).get("ip") != x["ip"]:
            with shelly_blocco:
                tutte = righe_shelly()
                tutte[ident]["shelly"]["ip"] = x["ip"]
                FILE_SHELLY.write_text(json.dumps(list(tutte.values())), encoding="utf-8")


def collega_shelly():
    """Mette gli Shelly salvati tra i dispositivi (va chiamata con il blocco preso)."""
    righe = righe_shelly()
    for ident in [i for i, d in dispositivi.items() if "shelly" in d and i not in righe]:
        dispositivi.pop(ident)
        di_connessione.pop(ident, None)
        stati.pop(ident, None)
    for ident, riga in righe.items():
        dispositivi[ident] = riga
        di_connessione[ident] = shelly


def aggiungi_shelly(x):
    if x["protetto"]:
        raise ValueError("questo Shelly ha una password: toglila dalla sua pagina e riprova")
    uscite, pinze = stato_shelly(x["ip"], x["gen"])
    if not uscite and not pinze:
        raise ValueError("questo Shelly non è un relè o una presa: per ora non lo gestisco")
    mappa = {str(n + 1): {"code": f"switch_{n + 1}", "type": "Boolean", "values": {}} for n in range(len(uscite))}
    for dp, codice, scala in (("19", "cur_power", 1), ("20", "cur_voltage", 1), ("18", "cur_current", 0)):
        mappa[dp] = {"code": codice, "type": "Integer", "values": {"scale": scala}}
    ident = "shelly-" + x["mac"]
    with shelly_blocco:
        righe = righe_shelly()
        nome = righe.get(ident, {}).get("name") or x["nome"]
        righe[ident] = {"id": ident, "name": nome, "category": "kg", "mapping": mappa, "shelly": {"ip": x["ip"], "gen": x["gen"]}}
        FILE_SHELLY.write_text(json.dumps(list(righe.values())), encoding="utf-8")
    with blocco:
        collega_shelly()
    shelly.aggiorna(ident, righe[ident])
    return nome


def lavoro_shelly(funzione, *argomenti):
    """Una ricerca o una configurazione per volta, in sottofondo."""
    with shelly_blocco:
        if shelly_stato["in_corso"]:
            raise HTTPException(409, "Sto già lavorando: aspetta un momento")
        shelly_stato.update(in_corso=True, errore=False, messaggio="Cerco...")

    def giro():
        try:
            funzione(*argomenti)
        except (HTTPException, ValueError, OSError) as e:
            shelly_stato.update(errore=True, messaggio=f"Non riuscito: {getattr(e, 'detail', e)}")
        except Exception as e:
            print("Errore Shelly:", repr(e), flush=True)
            shelly_stato.update(errore=True, messaggio="Non riuscito: errore imprevisto")
        finally:
            shelly_stato["in_corso"] = False
    threading.Thread(target=giro, daemon=True).start()


def cerca_shelly():
    shelly_stato.update(trovati=[], nuovi=[], messaggio="Cerco gli Shelly già nella rete di casa...")
    aggiunti = set(righe_shelly())
    shelly_stato["trovati"] = [dict(x, aggiunto="shelly-" + x["mac"] in aggiunti) for x in cerca_in_rete()]
    shelly_stato["wifi"] = aiutante_aggiornato(6)
    if shelly_stato["wifi"]:
        shelly_stato["messaggio"] = "Cerco con il Wi-Fi gli Shelly nuovi..."
        visto = json.loads(sistema("wifi-cerca"))
        shelly_stato.update(nuovi=visto["shelly"], reti=visto["reti"])
    quanti = len(shelly_stato["trovati"]) + len(shelly_stato["nuovi"])
    shelly_stato["messaggio"] = f"Ricerca finita: {quanti} Shelly trovati." if quanti else "Nessuno Shelly trovato."


def configura_shelly(ssid, rete, password):
    """Entra nella rete dello Shelly nuovo, gli da il Wi-Fi di casa e lo aspetta nella rete."""
    shelly_stato["messaggio"] = f"Mi collego a {ssid}..."
    sistema("wifi-collega", ssid)
    try:
        x = None
        for _ in range(8):
            x = chi_e_shelly(SHELLY_AP, 3)
            if x:
                break
            time.sleep(1)
        if not x:
            raise ValueError("lo Shelly non risponde: avvicinalo e riprova")
        if x["protetto"]:
            raise ValueError("questo Shelly ha una password: riportalo alle impostazioni di fabbrica")
        shelly_stato["messaggio"] = "Gli passo il Wi-Fi di casa..."
        if x["gen"] >= 2:
            sta = {"ssid": rete, "enable": True, **({"pass": password} if password else {})}
            r = chiama_shelly(SHELLY_AP, "/rpc", 8, {"id": 1, "method": "WiFi.SetConfig", "params": {"config": {"sta": sta}}})
            if r.get("error"):
                raise ValueError("lo Shelly ha rifiutato la rete o la password")
        else:
            chiama_shelly(SHELLY_AP, "/settings/sta?" + urllib.parse.urlencode({"enabled": 1, "ssid": rete, "key": password}), 8)
    finally:
        sistema("wifi-scollega")
    shelly_stato["messaggio"] = "Aspetto che entri nella rete di casa (fino a un minuto)..."
    fine = time.time() + 75
    while time.time() < fine:
        time.sleep(3)
        trovato = next((y for y in cerca_in_rete() if y["mac"] == x["mac"]), None)
        if trovato:
            nome = aggiungi_shelly(trovato)
            if trovato["gen"] >= 2:         # la sua rete senza password non serve piu
                try:
                    chiama_shelly(trovato["ip"], "/rpc", 5, {"id": 1, "method": "WiFi.SetConfig", "params": {"config": {"ap": {"enable": False}}}})
                except (OSError, ValueError):
                    pass
            shelly_stato.update(nuovi=[s for s in shelly_stato["nuovi"] if s != ssid], messaggio=f"{nome} aggiunto a Raptor Hub.")
            return
    raise ValueError("non è entrato nella rete di casa: controlla password e che il Wi-Fi sia a 2,4 GHz")


def righe_z2m():
    return {d["id"]: d for d in leggi_json(FILE_Z2M, []) if d.get("id")}


def collega_z2m():
    """Mette le righe di Zigbee2MQTT tra i dispositivi (va chiamata con il blocco preso)."""
    righe = righe_z2m()
    for ident in [i for i, d in dispositivi.items() if "z2m" in d and i not in righe]:
        dispositivi.pop(ident)
        di_connessione.pop(ident, None)
        stati.pop(ident, None)
    memoria = leggi_json(FILE_STATI, {})
    for ident, riga in righe.items():
        dispositivi[ident] = riga
        if ident not in stati and ident in memoria:
            stati[ident] = {"dps": dict(memoria[ident]["dps"]), "agg": memoria[ident]["agg"],
                            "errore": "", "salvato": True}
            for dp in ("123", "124", "128"):       # dopo un riavvio nessuno resta "in movimento" o "in vibrazione"
                if dp in stati[ident]["dps"]:
                    stati[ident]["dps"][dp] = "none"
        if ponte.online:
            di_connessione[ident] = ponte
        else:
            di_connessione.pop(ident, None)


visto = {}                  # id -> ora dell'ultimo segnale vero, detta da Zigbee2MQTT (last_seen)
VALVOLA_MUTA = 6 * 3600     # secondi di silenzio dopo i quali una testina non si considera piu presente


def ora_segnale(valore):
    """last_seen di Zigbee2MQTT (millisecondi, o una data scritta) in secondi. None se manca o non si capisce."""
    try:
        if isinstance(valore, (int, float)) and not isinstance(valore, bool):
            return valore / 1000 if valore > 0 else None
        return datetime.datetime.fromisoformat(valore.replace("Z", "+00:00")).timestamp()
    except (AttributeError, TypeError, ValueError, OverflowError, OSError):
        return None


def testina_muta(ident):
    agg = (stati.get(ident) or {}).get("agg")
    return bool(ident in visto and dp_testina(dispositivi.get(ident)) and agg and time.time() - agg > VALVOLA_MUTA)


def chiedi_ultimo_segnale(dati):
    """Se Zigbee2MQTT non dice quando ha sentito i dispositivi, lo si attiva; il riavvio fa rimandare tutto con l'ora."""
    avanzate = ((dati.get("config") or {}).get("advanced") or {})
    if avanzate.get("last_seen") != "disable" or ponte.chiesto_segnale:
        return
    ponte.chiesto_segnale = True
    with contextlib.suppress(OSError):
        ponte.mqtt.pubblica(Z2M + "bridge/request/options", {"options": {"advanced": {"last_seen": "epoch"}}})
        ponte.mqtt.pubblica(Z2M + "bridge/request/restart", "")


def messaggio_z2m(argomento, grezzo):
    if not argomento.startswith(Z2M):
        return
    resto = argomento[len(Z2M):]
    try:
        dati = json.loads(grezzo)
    except ValueError:
        dati = grezzo.decode("utf-8", "replace")
    if resto == "bridge/state":
        era = ponte.online
        ponte.online = (dati.get("state") if isinstance(dati, dict) else dati) == "online"
        with blocco:
            collega_z2m()
        if ponte.online and not era:        # dopo un blackout le luci possono essere tornate prima di noi
            for ident in list(leggi_json(FILE_LUCI, {})):
                ridai_luce(ident, 15)
    elif resto.endswith("/availability") and not resto.startswith("bridge/"):
        nome = resto[:-len("/availability")]
        ident = next((i for i, d in list(dispositivi.items()) if d.get("z2m", {}).get("nome") == nome), None)
        stato_ora = dati.get("state") if isinstance(dati, dict) else dati
        if ident:
            if stato_ora == "online" and disponibili.get(ident) == "offline":
                ridai_luce(ident)
            disponibili[ident] = stato_ora
    elif resto == "bridge/info" and isinstance(dati, dict):
        nome = nome_chiavetta((dati.get("coordinator") or {}).get("type", ""))
        righe = righe_z2m()
        if COORDINATORE in righe and righe[COORDINATORE]["name"] != nome:
            righe[COORDINATORE]["name"] = nome
            FILE_Z2M.write_text(json.dumps(list(righe.values())), encoding="utf-8")
            with blocco:
                collega_z2m()
        ponte.chiavetta = nome
        chiedi_ultimo_segnale(dati)
    elif resto == "bridge/devices" and isinstance(dati, list):
        righe = [{"id": COORDINATORE, "name": ponte.chiavetta or nome_chiavetta(), "category": "wg2", "mapping": {},
                  "z2m": {"nome": "", "leggi": {}, "scrivi": {}}}]
        righe += [riga_z2m(x) for x in dati if x.get("type") != "Coordinator" and x.get("definition")]
        prima = righe_z2m()
        FILE_Z2M.write_text(json.dumps(righe), encoding="utf-8")
        with blocco:
            collega_z2m()
        for riga in righe:          # chi e alimentato dalla rete puo dire subito come sta
            if riga["id"] not in prima and riga["z2m"].get("rete_elettrica") and "1" in riga["mapping"]:
                chiavi = [k for k, r in riga["z2m"]["leggi"].items() if r[1] == "uguale"]
                ponte.mqtt.pubblica(f"{Z2M}{riga['z2m']['nome']}/get", {k: "" for k in chiavi})
    elif resto == "bridge/response/permit_join" and isinstance(dati, dict):
        if pairing["in_corso"] and dati.get("status") == "error":
            pairing["rifiuto"] = str(dati.get("error", "errore"))[:200]
    elif resto == "bridge/response/device/reporting/configure" and isinstance(dati, dict):
        risposta_cadenza(dati)
    elif resto == "bridge/logging" and isinstance(dati, dict) and dati.get("level") == "error":
        nota_consegna(str(dati.get("message", "")))
    elif resto == "bridge/event" and isinstance(dati, dict):
        evento_z2m(dati.get("type"), dati.get("data") or {})
    elif isinstance(dati, dict) and not resto.startswith("bridge/"):
        with blocco:
            d = next((d for d in dispositivi.values() if d.get("z2m", {}).get("nome") == resto), None)
        if not d or d["id"] == COORDINATORE:
            return
        quando = ora_segnale(dati.get("last_seen"))
        if quando:
            visto[d["id"]] = quando
        else:
            visto.pop(d["id"], None)
        if not quando or time.time() - quando < 30:
            manda_cadenza(d["id"])      # ha appena parlato: e il momento buono
        sentiti = {c["k"]: dentro(dati, c["k"]) for c in d["z2m"].get("altri", []) if c["t"] != "colore" and dentro(dati, c["k"]) is not None}
        for k in ("eurotronic_error_status", "error_status"):     # l'errore che la testina mostra sul display
            if isinstance(dati.get(k), int):
                sentiti[k] = dati[k]
        extra_z2m.setdefault(d["id"], {}).update(sentiti)
        impara_luce(d, dati)
        dps = {}
        for chiave, (dp, genere, extra) in d["z2m"]["leggi"].items():
            v = dati.get(chiave)
            if v is None:
                continue
            if genere == "uguale":
                dps[dp] = v == extra
            elif genere == "sino":
                dps[dp] = extra[0] if v else extra[1]
            elif genere == "numero" and isinstance(v, (int, float)):
                dps[dp] = round(v * extra)
            elif genere == "testo":
                dps[dp] = v
        lqi = dati.get("linkquality")
        if isinstance(lqi, int):
            segnali[d["id"]] = {"valore": lqi, "tipo": "LQI", "tacche": tacche(lqi, "LQI", None), "ora": time.time()}
        conferma_movimento(d["id"], dps)
        trattieni_movimento(d["id"], dps)
        scossa(d, dati, dps)
        premuto(d, dati)
        if d["id"] in luci_da_ridare and dati.get("state") == "ON" and d["id"] not in luci_in_ripristino:
            luci_da_ridare.discard(d["id"])
            luci_ferme[d["id"]] = time.time() + 3
            ricordo = leggi_json(FILE_LUCI, {}).get(d["id"], {})
            corpo = pacchetto_luce(ricordo, True)
            if corpo:
                with contextlib.suppress(OSError):
                    ponte.mqtt.pubblica(f"{Z2M}{d['z2m']['nome']}/set", corpo)
        if dps:
            aggiorna_stato(d["id"], {"dps": dps})
        elif sentiti or "linkquality" in dati:      # ha parlato senza valori da mostrare: e comunque vivo
            with blocco:
                registra(d["id"], stati.setdefault(d["id"], {"dps": {}, "agg": None, "errore": ""}), {})


# tasti senza fili: ogni pressione e un fatto a se, non uno stato ("release" non serve: il tasto si lascia sempre)
PRESSIONI = {"single": "premuto una volta", "double": "premuto due volte", "triple": "premuto tre volte",
             "quadruple": "premuto quattro volte", "hold": "tenuto premuto", "long": "tenuto premuto", "shake": "scosso"}
FILE_TASTI = CARTELLA / "tasti.json"       # le ultime pressioni di ogni tasto
TASTO_ACCESO = 5        # secondi in cui la scheda mostra la pressione appena fatta


def premuto(d, dati):
    """Il tasto ha mandato un gesto: lo si ricorda e partono le automazioni che lo aspettano."""
    azione, ident = dati.get("action"), d["id"]
    mappa = (dispositivi.get(ident) or {}).get("mapping") or {}
    if azione not in PRESSIONI or (mappa.get("129") or {}).get("code") != "button_action":
        return
    with blocco:
        tutte = leggi_json(FILE_TASTI, {})
        tutte[ident] = ([{"azione": azione, "quando": time.time()}] + tutte.get(ident, []))[:3]
        FILE_TASTI.write_text(json.dumps(tutte), encoding="utf-8")
        annota("tasti", f"{dispositivi[ident].get('name', ident)}: {PRESSIONI[azione]}")
        for r in automazioni:
            c = cond_di(r)
            if r["sensore"] == ident and c["tipo"] == "tasto" and c["valore"] == azione:
                evento(r, True)


def scheda_tasto(ident):
    ultime = leggi_json(FILE_TASTI, {}).get(ident, [])
    return {"ultime": [{"cosa": PRESSIONI.get(x["azione"], x["azione"]), "quando": x["quando"]} for x in ultime],
            "adesso": bool(ultime) and time.time() - ultime[0]["quando"] < TASTO_ACCESO}


scosse = {}             # id sensore di vibrazione -> attesa prima di dichiararlo di nuovo fermo
FINE_SCOSSA = 5         # secondi in cui resta "in vibrazione" dopo il colpo


def scossa(d, dati, dps):
    """Chi segnala i colpi uno per uno torna fermo dopo pochi secondi: lo stato "vibrazione" che
    Zigbee2MQTT tiene acceso per 90 secondi, e ripete a ogni messaggio, non conta."""
    if not d["z2m"].get("colpi"):
        return
    ident = d["id"]
    if dati.get("action") in ("vibration", "tilt", "drop"):
        dps["128"] = "vibration"
        if scosse.get(ident):
            scosse[ident].cancel()
        scosse[ident] = threading.Timer(FINE_SCOSSA, ferma_scossa, args=(ident,))
        scosse[ident].daemon = True
        scosse[ident].start()
    elif scosse.get(ident) or dati.get("vibration"):
        dps.pop("128", None)


def ferma_scossa(ident):
    scosse.pop(ident, None)
    if ident in dispositivi:
        aggiorna_stato(ident, {"dps": {"128": "none"}})


riposi = {}     # id sensore -> attesa in corso prima di dichiararlo libero
ATTESE = (120, 180, 300, 600, 900, 1800)


def attesa_extra(ident):
    """Secondi da aggiungere al minuto del sensore, secondo il tempo di riposo scelto."""
    return max(0, leggi_json(FILE_RIPOSO, {}).get(ident, 0) - 60)


def libera(ident):
    """Finita l'attesa (o cambiata la scelta): il sensore torna "nessun movimento"."""
    attesa = riposi.pop(ident, None)
    if attesa:
        attesa.cancel()
        if ident in dispositivi:
            aggiorna_stato(ident, {"dps": {"123": "none"}})


movimento_grezzo = {}     # id -> ultimo valore detto dal sensore
rilevamenti = {}          # id -> quando ha rilevato le ultime volte
FINESTRA_PROPOSTA = 300


def scelta_conferma(ident):
    """(quanti rilevamenti servono, entro quanti secondi)."""
    s = leggi_json(FILE_CONFERMA, {}).get(ident) or {}
    return s.get("n", 1), s.get("t", FINESTRA_PROPOSTA)


def conferma_movimento(ident, dps):
    """Con la conferma contano solo N rilevamenti entro il tempo scelto: i primi vengono taciuti."""
    valore = dps.get("123")
    if valore is None:
        return
    nuovo = valore == "pir" and movimento_grezzo.get(ident) != "pir"
    movimento_grezzo[ident] = valore
    if valore != "pir":
        return
    quanti, finestra = scelta_conferma(ident)
    adesso = time.time()
    if nuovo:
        rilevamenti[ident] = [q for q in rilevamenti.get(ident, []) if adesso - q <= finestra][-9:] + [adesso]
    contati = len([q for q in rilevamenti.get(ident, []) if adesso - q <= finestra])
    if quanti <= 1 or contati >= quanti or stati.get(ident, {}).get("dps", {}).get("123") == "pir":
        return
    if nuovo:
        annota("movimento", f"{dispositivi.get(ident, {}).get('name', ident)}: rilevamento {contati} di {quanti}, aspetto conferma")
    del dps["123"]


def trattieni_movimento(ident, dps):
    """Rimanda il "nessun movimento" del tempo scelto; un nuovo movimento annulla l'attesa."""
    if dps.get("123") == "pir":
        attesa = riposi.pop(ident, None)
        if attesa:                  # per il pannello non si era mai fermato: segna comunque il nuovo movimento
            attesa.cancel()
            momenti = leggi_json(FILE_MOVIMENTI, {})
            momenti[ident] = time.time()
            FILE_MOVIMENTI.write_text(json.dumps(momenti), encoding="utf-8")
    elif dps.get("123") == "none" and stati.get(ident, {}).get("dps", {}).get("123") == "pir":
        secondi = attesa_extra(ident)
        if secondi:
            del dps["123"]
            if ident not in riposi:
                riposi[ident] = threading.Timer(secondi, libera, args=(ident,))
                riposi[ident].daemon = True
                riposi[ident].start()


def voce_riposo(d):
    """La scelta "torna a riposo dopo", per i sensori di movimento sulla chiavetta."""
    codici = {i.get("code") for i in (d.get("mapping") or {}).values()}
    if "z2m" not in d or "pir" not in codici:
        return None
    regolabile = "motion_timeout" in codici
    durata = lambda s: f"{s} secondi" if s < 60 else "1 minuto" if s == 60 else f"{s // 60} minuti"
    # col minuto fisso nel sensore (es. SNZB-03) un tempo piu corto sarebbe solo apparenza
    tempi = ((5, 10, 15, 30) if regolabile else ()) + (60,) + ATTESE
    return {"dp": "riposo", "codice": "riposo", "tipo": "scelta", "nome": "Torna a riposo dopo",
            "aiuto": ("Senza movimenti per questo tempo. Se non cambia subito, premi il tasto del sensore e riprova."
                      if regolabile else "Questo sensore resta sempre occupato almeno 1 minuto: è fisso, non si può abbassare."),
            "opzioni": [[str(s), durata(s)] for s in tempi]}


def voci_conferma(d):
    """Contro i falsi allarmi: dopo quanti rilevamenti segnalare, ed entro quanto tempo."""
    if not voce_riposo(d):
        return []
    quanti = scelta_conferma(d["id"])[0]
    voci = [{"dp": "conferma_n", "codice": "conferma_n", "tipo": "scelta", "nome": "Segnala il movimento dopo",
             "aiuto": "I rilevamenti prima di quello scelto non fanno scattare automazioni né avvisi.",
             "opzioni": [[str(n), f"{n} rilevament{'o' if n == 1 else 'i'}"] for n in (1, 2, 3, 4, 5)]}]
    if quanti > 1:
        voci.append({"dp": "conferma_t", "codice": "conferma_t", "tipo": "scelta", "nome": f"{quanti} rilevamenti entro",
                     "aiuto": avviso_conferma(d) or "Passato questo tempo il conteggio riparte.",
                     "opzioni": [[str(s), f"{s} secondi" if s < 60 else f"{s // 60} minut{'o' if s == 60 else 'i'}"]
                                 for s in (30, 60, 120, 180, 300, 600, 900, 1800)]})
    return voci


def avviso_conferma(d):
    """Un sensore col minuto fisso non puo rilevare piu di una volta al minuto."""
    quanti, finestra = scelta_conferma(d["id"])
    if quanti > 1 and "motion_timeout" not in d["z2m"]["leggi"] and finestra < (quanti - 1) * 65:
        minimo = next(m for m in (2, 3, 5, 10) if m * 60 >= (quanti - 1) * 65)
        return f"⚠ Questo sensore rileva al massimo una volta al minuto: scegli almeno {minimo} minuti, altrimenti non segnala mai."
    return ""


def imposta_riposo(d, secondi):
    ident = d["id"]
    if "motion_timeout" in d["z2m"]["leggi"]:
        w = di_connessione.get(ident)
        if not w:
            raise HTTPException(409, "dispositivo non raggiungibile")
        w.comandi.put((ident, "133", min(secondi, 60)))
    scelte = leggi_json(FILE_RIPOSO, {})
    scelte[ident] = secondi
    FILE_RIPOSO.write_text(json.dumps(scelte), encoding="utf-8")
    libera(ident)


# grandezza -> (cluster Zigbee, variazione minima che fa trasmettere subito: 0,2 gradi e 1% di umidita)
CADENZE = {"va_temperature": ("msTemperatureMeasurement", 20), "va_humidity": ("msRelativeHumidity", 100)}
tentativi_cadenza = {}      # id sensore -> ora dell'ultimo invio


def manda_cadenza(ident, subito=False):
    """Manda al sensore la cadenza scelta, se non l'ha ancora confermata. Riceve solo quando e sveglio."""
    scelta, d = leggi_json(FILE_CADENZA, {}).get(ident), dispositivi.get(ident)
    if not d or not scelta or not scelta["manca"]:
        return
    if not subito and time.time() - tentativi_cadenza.get(ident, 0) < 20:
        return
    tentativi_cadenza[ident] = time.time()
    for cluster, variazione in CADENZE.values():
        if cluster not in scelta["manca"]:
            continue
        try:
            ponte.mqtt.pubblica(Z2M + "bridge/request/device/reporting/configure", {
                "id": d["z2m"]["nome"], "endpoint": 1, "cluster": cluster, "attribute": "measuredValue",
                "minimum_report_interval": 30, "maximum_report_interval": scelta["minuti"] * 60,
                "reportable_change": variazione, "transaction": f"cad|{ident}|{scelta['minuti']}|{cluster}"})
        except OSError:
            return


def insisti_cadenza(ident, minuti):
    """Per due minuti dopo la scelta riprova, in attesa che si prema il tasto del sensore."""
    for _ in range(10):
        time.sleep(12)
        scelta = leggi_json(FILE_CADENZA, {}).get(ident)
        if not scelta or scelta["minuti"] != minuti or not scelta["manca"]:
            return
        manda_cadenza(ident, True)


def risposta_cadenza(dati):
    pezzi = str(dati.get("transaction", "")).split("|")
    if len(pezzi) != 4 or pezzi[0] != "cad":
        return
    _, ident, minuti, cluster = pezzi
    with blocco:
        scelte = leggi_json(FILE_CADENZA, {})
        scelta = scelte.get(ident)
        if scelta and str(scelta["minuti"]) == minuti and cluster in scelta["manca"]:
            if dati.get("status") == "ok":
                scelta["manca"].remove(cluster)
                scelta.pop("errore", None)
            else:
                scelta["errore"] = str(dati.get("error") or "errore")[:160]
            FILE_CADENZA.write_text(json.dumps(scelte), encoding="utf-8")


def in_ritardo(d, eta):
    """Un sensore di temperatura che tace oltre il tempo scelto negli avvisi (due ore di partenza).
    Molti sensori parlano solo quando cambia qualcosa: sotto quel tempo il silenzio e normale."""
    if eta is None or "va_temperature" not in {i.get("code") for i in (d.get("mapping") or {}).values()}:
        return False
    return eta > soglie_allarmi()["sensore"] * 60


def voce_cadenza(d):
    codici = {i.get("code") for i in (d.get("mapping") or {}).values()}
    if "z2m" not in d or "va_temperature" not in codici or d["z2m"].get("cadenza_fissa"):
        return None
    scelta = leggi_json(FILE_CADENZA, {}).get(d["id"])
    aiuto = ("Più trasmette spesso, prima si scarica la pila." if not scelta else
             "✓ Il sensore ha confermato." if not scelta["manca"] else
             "In attesa: premi brevemente il tasto del sensore per svegliarlo."
             + (f" Ultima risposta di Zigbee2MQTT: {scelta['errore']}" if scelta.get("errore") else ""))
    return {"dp": "cadenza", "codice": "cadenza", "tipo": "scelta", "nome": "Aggiorna almeno ogni", "aiuto": aiuto,
            "opzioni": [["5", "5 minuti"], ["10", "10 minuti"], ["30", "30 minuti"], ["60", "1 ora"]]}


def imposta_cadenza(d, minuti):
    codici = {i.get("code") for i in (d.get("mapping") or {}).values()}
    with blocco:
        scelte = leggi_json(FILE_CADENZA, {})
        scelte[d["id"]] = {"minuti": minuti, "manca": [c for k, (c, _) in CADENZE.items() if k in codici]}
        FILE_CADENZA.write_text(json.dumps(scelte), encoding="utf-8")
    manda_cadenza(d["id"], True)
    threading.Thread(target=insisti_cadenza, args=(d["id"], minuti), daemon=True).start()


def segui_z2m():
    while True:
        try:
            ponte.mqtt.ascolta(Z2M + "#", messaggio_z2m)
        except OSError:
            pass            # Mosquitto non c'e o si sta riavviando
        if ponte.online:
            ponte.online = False
            with blocco:
                collega_z2m()
        time.sleep(10)


def trovato(ident, nome, stato):
    """Aggiunge o aggiorna una riga nella finestra di ricerca (stato: leggo, pronto, ignoto)."""
    with blocco:
        voce = next((x for x in pairing["trovati"] if x["id"] == ident), None)
        if not voce:
            voce = {"id": ident}
            pairing["trovati"] = pairing["trovati"] + [voce]
        voce.update(nome=nome, stato=stato)


def evento_z2m(tipo, dati):
    """Quello che Zigbee2MQTT racconta mentre un dispositivo entra nella rete."""
    ident = dati.get("ieee_address")
    if tipo == "device_announce" and ident:      # si e riacceso o ricollegato
        ridai_luce("z2m-" + ident)
    if not (pairing["in_corso"] and pairing["zigbee"] and ident):
        return
    if tipo == "device_joined":
        trovato(ident, dati.get("friendly_name") or ident, "leggo")
    elif tipo == "device_interview":
        definizione = dati.get("definition") or {}
        nome = dati.get("friendly_name") or ident
        if nome == ident:
            nome = f"{definizione.get('vendor', '')} {definizione.get('model', '')}".strip() or ident
        stato = {"started": "leggo", "failed": "ignoto"}.get(dati.get("status"))
        trovato(ident, nome, stato or ("pronto" if dati.get("supported") else "ignoto"))


def pairing_z2m(solo="", chi="Chiavetta Zigbee"):
    """solo: "" tutta la rete, "coordinator" la sola chiavetta, oppure il nome del ripetitore scelto."""
    try:
        prima = set(righe_z2m())
        richiesta = {"time": DURATA_PAIRING}
        if solo:
            richiesta["device"] = solo
        ponte.mqtt.pubblica(Z2M + "bridge/request/permit_join", richiesta)
        fine = time.time() + DURATA_PAIRING
        while time.time() < fine:           # resta in ascolto: i dispositivi possono essere piu di uno
            if pairing.get("rifiuto"):
                break
            pairing["messaggio"] = (f"{chi} in ascolto ({max(0, int(fine - time.time()))} s): "
                                    "metti ora il dispositivo in modalita pairing.")
            if annulla_pairing.wait(1):
                break
            for ident, r in righe_z2m().items():     # per sicurezza, anche dall'elenco dei dispositivi
                if ident not in prima:
                    trovato(r["node_id"], r["name"], "pronto")
        ponte.mqtt.pubblica(Z2M + "bridge/request/permit_join", {"time": 0})
        quanti = len(pairing["trovati"])
        pairing["messaggio"] = (f"Zigbee2MQTT non ha aperto la rete: {pairing['rifiuto']}" if pairing.get("rifiuto") else
                                "Dispositivi trovati: " + ", ".join(x["nome"] for x in pairing["trovati"]) if quanti
                                else "Ricerca fermata." if annulla_pairing.is_set()
                                else "Nessun nuovo dispositivo trovato. Riprova.")
    except OSError as e:
        pairing["messaggio"] = f"Pairing fallito: {e}"
    finally:
        pairing["in_corso"] = False


class Connessione(threading.Thread):
    """Un thread per ogni connessione: un dispositivo Wi-Fi, o il gateway con i suoi figli."""

    def __init__(self, principale, figli, ip, versione):
        super().__init__(daemon=True)
        self.principale, self.figli = principale, figli
        self.ip, self.versione = ip, versione
        self.comandi = queue.Queue()
        self.fermati = threading.Event()

    def crea(self):
        dev = tinytuya.OutletDevice(
            self.principale["id"], address=self.ip, local_key=self.principale["key"],
            version=self.versione, persist=True, connection_timeout=2)
        dev.set_socketRetryLimit(1)
        dev.set_socketRetryDelay(1)
        bersagli = {}
        if self.figli:
            for f in self.figli:
                bersagli[f["id"]] = tinytuya.OutletDevice(f["id"], cid=f["node_id"], parent=dev)
        else:
            bersagli[self.principale["id"]] = dev
        return dev, bersagli

    def smista(self, dati, bersagli, predefinito):
        if not dati:
            return
        elenco = dati.get("data")
        if isinstance(elenco, dict) and ("online" in elenco or "offline" in elenco):
            self.segna_online(elenco, bersagli)
            return
        figlio = dati.get("device")
        ident = figlio.id if figlio is not None else predefinito
        if ident in bersagli:
            aggiorna_stato(ident, dati)
        elif "Err" in dati:  # errore della connessione: vale per tutti
            for i in bersagli:
                aggiorna_stato(i, dati)

    def segna_online(self, elenco, bersagli):
        with blocco:
            for f in self.figli:
                stato = stati.setdefault(f["id"], {"dps": {}, "agg": None, "errore": ""})
                if f["node_id"] in (elenco.get("offline") or []):
                    stato["offline"] = True
                elif f["node_id"] in (elenco.get("online") or []):
                    stato["offline"] = False

    def run(self):
        dev = None
        try:
            dev, bersagli = self.crea()
            solo = None if self.figli else self.principale["id"]
            prossima_lettura = prossimo_battito = 0
            da_leggere = []
            figli = {f["id"]: f for f in self.figli} or {self.principale["id"]: self.principale}
            consumi = {i: [int(dp) for dp, info in (f.get("mapping") or {}).items()
                           if info.get("code") in CODICI_CONSUMO] for i, f in figli.items()}
            richieste = []          # (ora, id) delle richieste di consumo in programma
            prossimi_consumi = 0
            while not self.fermati.is_set():
                try:
                    try:
                        ident, dp, valore = self.comandi.get_nowait()
                        self.smista(bersagli[ident].set_value(dp, valore, nowait=True), bersagli, ident)
                        if consumi.get(ident):
                            richieste += [(time.time() + s, ident) for s in DOPO_COMANDO]
                    except queue.Empty:
                        pass
                    ora = time.time()
                    if ora >= prossima_lettura:
                        da_leggere = list(bersagli)
                        prossima_lettura = ora + 30
                        if self.figli:
                            self.smista(dev.subdev_query(nowait=True), bersagli, solo)
                    if ora >= prossimi_consumi:
                        richieste += [(ora, i) for i, dps in consumi.items() if dps]
                        prossimi_consumi = ora + OGNI_CONSUMI
                    pronta = next((r for r in sorted(richieste) if r[0] <= ora), None)
                    if pronta:      # una alla volta, per non affollare la connessione
                        richieste.remove(pronta)
                        # chiede al dispositivo di rimisurare: la risposta arriva con i nuovi valori
                        self.smista(bersagli[pronta[1]].updatedps(consumi[pronta[1]], nowait=True),
                                    bersagli, pronta[1])
                    if da_leggere:
                        ident = da_leggere.pop()
                        self.smista(bersagli[ident].status(nowait=True), bersagli, ident)
                    if ora >= prossimo_battito:
                        dev.heartbeat(nowait=True)
                        prossimo_battito = ora + 10
                    dati = dev.receive()
                    self.smista(dati, bersagli, solo)
                    if dati and "Err" in dati:
                        self.fermati.wait(5)
                except Exception as e:  # la connessione non deve mai morire
                    for i in bersagli:
                        aggiorna_stato(i, {"Err": 1, "Error": str(e)})
                    self.fermati.wait(5)
        except Exception as e:
            aggiorna_stato(self.principale["id"], {"Err": 1, "Error": str(e)})
        finally:
            if dev:
                dev.close()


def e_sub(d, rete):
    """Un dispositivo Zigbee non compare mai nella rete locale: se si vede, e diretto."""
    if d.get("category") in CATEGORIE_GATEWAY or "gateway" in d.get("name", "").lower():
        return False    # un gateway va sempre trattato come diretto
    return bool(d.get("sub") or d.get("parent")) and d["id"] not in rete


def e_gateway(d, genitori, rete):
    if e_sub(d, rete):
        return False
    return d["id"] in genitori or d.get("category") in CATEGORIE_GATEWAY or "gateway" in d.get("name", "").lower()


def avvia_connessioni():
    """(Ri)legge devices.json e apre le connessioni."""
    for w in lavoratori:
        w.fermati.set()
    for w in lavoratori:
        w.join(timeout=5)
    lavoratori.clear()

    righe = [d for d in leggi_json(FILE_DISPOSITIVI, []) if d.get("id") and d.get("key")]
    cache = leggi_json(FILE_IP, {})
    nuovi = {d["id"]: d for d in righe}
    nuovi.update(righe_z2m())          # quelli di Zigbee2MQTT si collegano a parte
    nuovi.update(righe_shelly())
    genitori = {d.get("parent") for d in righe if d.get("parent")}
    gateway = sorted((d for d in righe if e_gateway(d, genitori, cache)),
                     key=lambda d: d["id"] not in cache)   # prima quelli visti in rete

    figli = {}
    for d in righe:
        if d.get("node_id") and e_sub(d, cache):
            padre = (next((g["id"] for g in gateway if g["key"] == d["key"]), None)
                     or d.get("parent") or (gateway[0]["id"] if gateway else None))
            figli.setdefault(padre, []).append(d)

    mappa = {}
    for d in righe:
        if e_sub(d, cache):
            continue
        noto = cache.get(d["id"], {})
        ip = noto.get("ip") or d.get("ip")
        versione = noto.get("version") or d.get("version")
        suoi = figli.get(d["id"], [])
        if not ip or not versione or (d in gateway and not suoi):
            continue
        w = Connessione(d, suoi, ip, float(versione))
        lavoratori.append(w)
        for f in suoi or [d]:
            mappa[f["id"]] = w

    with blocco:
        dispositivi.clear()
        dispositivi.update(nuovi)
        di_connessione.clear()
        di_connessione.update(mappa)
        padri.clear()
        padri.update({f["id"]: g for g, elenco in figli.items() for f in elenco})
        padri.update({i: COORDINATORE for i in righe_z2m() if i != COORDINATORE})
        buoni = {i: s for i, s in stati.items() if i in nuovi and s.get("agg") and not s.get("errore")}
        stati.clear()
        for ident, m in leggi_json(FILE_STATI, {}).items():
            if ident in nuovi:
                stati[ident] = {"dps": m["dps"], "agg": m["agg"], "errore": "", "salvato": True}
        stati.update(buoni)
        collega_z2m()
        collega_shelly()
    for w in lavoratori:
        w.start()
    zigbee = [f["id"] for elenco in figli.values() for f in elenco]
    if zigbee and FILE_CLOUD.exists():
        threading.Thread(target=recupera_dal_cloud, args=(zigbee,), daemon=True).start()


def esito_scansione(trovati):
    """Riga breve in alto; l'elenco va nella finestrella."""
    scansione["trovati"] = [{"id": i if i in dispositivi else "", "nome": dispositivi.get(i, {}).get("name", "Non ancora in Raptor Hub"),
                             "ip": info.get("ip") or ""} for i, info in trovati.items()]
    n = len(trovati)
    if not n:
        return "Scansione completata: nessun dispositivo Wi-Fi Tuya ha risposto."
    return f"Scansione completata: {n} dispositiv{'o' if n == 1 else 'i'} Wi-Fi trovat{'o' if n == 1 else 'i'}."


def esegui_scansione():
    try:
        trovati = tinytuya.deviceScan(verbose=False, color=False, poll=False, byID=True)
        cache = leggi_json(FILE_IP, {})
        for ident, info in trovati.items():
            if info.get("ip") and info.get("version"):
                cache[ident] = {"ip": info["ip"], "version": str(info["version"])}
        FILE_IP.write_text(json.dumps(cache, indent=2), encoding="utf-8")
        avvia_connessioni()
        scansione["messaggio"] = esito_scansione(trovati)
    except Exception as e:
        scansione["messaggio"] = f"Scansione fallita: {e}"
        avvia_connessioni()
    finally:
        scansione["in_corso"] = False


def avvia_scansione():
    with blocco:
        if scansione["in_corso"]:
            return
        scansione.update(in_corso=True, tipo="scan", messaggio="Scansione in corso (circa 20 secondi)...")
    threading.Thread(target=esegui_scansione, daemon=True).start()


def controlla_risposta(r):
    """Solleva un errore leggibile se il cloud Tuya ha rifiutato la richiesta."""
    if not isinstance(r, dict) or not r.get("success"):
        r = r or {}
        raise RuntimeError(r.get("msg") or r.get("Payload") or r.get("Error") or "risposta non valida")


def scarica_elenco(cloud, tieni_mancanti=True):
    """Scarica l'elenco dei dispositivi dal cloud e lo unisce a quello locale."""
    vecchi = leggi_json(FILE_DISPOSITIVI, [])
    nuovi = cloud.getdevices(False, oldlist=vecchi, include_map=True)
    if not isinstance(nuovi, list) or not nuovi:
        dettaglio = nuovi.get("Payload") or nuovi.get("Error") if isinstance(nuovi, dict) else "elenco vuoto"
        raise RuntimeError(f"elenco dispositivi non scaricato: {dettaglio}")
    per_id = {d["id"]: d for d in vecchi}
    for d in nuovi:
        prima = per_id.get(d["id"], {})
        if d.get("gateway_id"):
            d["parent"] = d.pop("gateway_id")
        for campo in ("ip", "version", "parent", "node_id", "mapping"):
            if not d.get(campo) and prima.get(campo):
                d[campo] = prima[campo]
    presenti = {d["id"] for d in nuovi}
    mancanti = [d for d in vecchi if d["id"] not in presenti] if tieni_mancanti else []
    return nuovi + mancanti, set(per_id)


def apri_cloud():
    if not FILE_CLOUD.exists():
        raise RuntimeError("manca tinytuya.json (lo crea il wizard)")
    cloud = tinytuya.Cloud(configFile=str(FILE_CLOUD))
    if cloud.error:
        raise RuntimeError(cloud.error.get("Payload", "accesso al cloud fallito"))
    # il wizard salva "scan" come ID: serve quello di un dispositivo vero
    if str(cloud.apiDeviceID or "").strip().lower() in ("", "scan"):
        righe = leggi_json(FILE_DISPOSITIVI, [])
        visti = leggi_json(FILE_IP, {})
        candidati = sorted((d for d in righe if not d.get("sub")), key=lambda d: d["id"] not in visti)
        cloud.apiDeviceID = candidati[0]["id"] if candidati else None
    return cloud


def salva_elenco(elenco):
    if FILE_DISPOSITIVI.exists():   # copia di sicurezza
        FILE_DISPOSITIVI.with_suffix(".json.bak").write_bytes(FILE_DISPOSITIVI.read_bytes())
    FILE_DISPOSITIVI.write_text(json.dumps(elenco, indent=4), encoding="utf-8")


def esegui_sincronizzazione():
    """Allinea devices.json all'app Tuya (aggiunti e rimossi), poi cerca gli IP."""
    try:
        elenco, noti = scarica_elenco(apri_cloud(), tieni_mancanti=False)
        salva_elenco(elenco)
        ora = {d["id"] for d in elenco}
        esito = f"Sincronizzato: {len(ora)} dispositivi, {len(ora - noti)} nuovi, {len(noti - ora)} rimossi."
        try:
            with blocco_stanze:
                importa_stanze()
        except Exception as e:
            esito += f" Stanze non lette: {e}"
        esegui_scansione()
        scansione["messaggio"] = esito
    except Exception as e:
        scansione.update(in_corso=False, messaggio=f"Sincronizzazione fallita: {e}")


def esegui_pairing(gateway, nome):
    aperto = False
    cloud = None
    url = f"/v1.0/devices/{gateway}/enabled-sub-discovery"
    try:
        cloud = apri_cloud()
        controlla_risposta(cloud.cloudrequest(url, action="PUT", query={"duration": DURATA_PAIRING}))
        aperto = True
        fine = time.time() + DURATA_PAIRING + 10
        aggiunti = []
        while time.time() < fine and not aggiunti:
            resto = max(0, int(fine - time.time()))
            pairing["messaggio"] = (f"{nome} in ascolto ({resto} s): metti ora il dispositivo "
                                    "in modalita pairing.")
            if annulla_pairing.wait(10):
                break
            elenco, noti = scarica_elenco(cloud)
            aggiunti = [d for d in elenco if d["id"] not in noti]
        if aggiunti:
            salva_elenco(elenco)
            avvia_connessioni()
            for d in aggiunti:
                trovato(d["id"], d.get("name", d["id"]), "pronto")
            pairing["messaggio"] = f"Aggiunto a {nome}: " + ", ".join(d.get("name", d["id"]) for d in aggiunti)
        elif annulla_pairing.is_set():
            pairing["messaggio"] = "Pairing annullato."
        else:
            pairing["messaggio"] = "Nessun nuovo dispositivo trovato. Riprova."
    except Exception as e:
        pairing["messaggio"] = f"Pairing fallito: {e}"
    finally:
        if aperto:  # richiude il gateway
            try:
                cloud.cloudrequest(url, action="PUT", query={"duration": 0})
            except Exception:
                pass
        pairing["in_corso"] = False


def trova_versione(d, ip):
    """Prova le versioni del protocollo: restituisce quella con cui il dispositivo risponde."""
    for versione in (3.4, 3.5, 3.3):
        dev = tinytuya.Device(d["id"], address=ip, local_key=d["key"],
                              version=versione, connection_timeout=3)
        dev.set_socketRetryLimit(1)
        dev.set_socketRetryDelay(1)
        try:
            r = dev.status()
        finally:
            dev.close()
        # 901/905 = non si connette, 914 = chiave o versione sbagliata
        if r and str(r.get("Err")) not in ("901", "905", "914"):
            return versione
    return None


def leggi_fase(valore):
    """phase_a (interruttori con contatore): 8 byte in base64 = tensione, corrente, potenza."""
    try:
        b = base64.b64decode(valore, validate=True)
    except (ValueError, TypeError):
        return []
    if len(b) != 8:
        return []
    return [f"Corrente: {int.from_bytes(b[2:5], 'big') / 1000} A",
            f"Potenza: {int.from_bytes(b[5:8], 'big')} W",
            f"Tensione: {int.from_bytes(b[0:2], 'big') / 10} V"]


def scheda(d, genitori, rete):
    stato = stati.get(d["id"], {"dps": {}, "agg": None, "errore": ""})
    mappa = d.get("mapping") or {}
    interruttori, misure = [], []
    # sensore di apertura: si mostra come finestra aperta/chiusa, senza pulsante
    contatto = None
    sensore = e_sensore(d, rete)
    contatto = valore_contatto(d["id"]) if sensore else None
    movimento = None        # sensori di movimento e di presenza
    vibrazione = True if stato["dps"].get("128") == "vibration" else None
    if vibrazione is None and any((i or {}).get("code") == "vibration_state" for i in mappa.values()):
        vibrazione = False          # fermo, anche prima del primo messaggio
    for dp, valore in sorted(stato["dps"].items(), key=lambda x: int(x[0])):
        info = mappa.get(dp) or {}
        codice = info.get("code", "")
        if codice in ("pir", "presence_state"):
            movimento = valore != "none"
        if sensore and isinstance(valore, bool):
            continue
        if isinstance(valore, bool) and (codice.startswith("switch") or (not mappa and dp == "1")):
            interruttori.append({"dp": dp, "nome": codice or "switch", "acceso": valore,
                                 "etichetta": nomi_tasti(d["id"]).get(str(dp), "")})
        elif codice == "phase_a":
            misure.extend(leggi_fase(valore))
        elif codice == "battery_state":
            misure.append(f"Batteria: {valore}")
        elif codice in MISURE and isinstance(valore, (int, float)):
            extra = info.get("values") or {}
            if isinstance(extra, str):
                extra = json.loads(extra)
            etichetta, unita = MISURE[codice]
            numero = round(valore / 10 ** extra.get("scale", 0), 2)
            if codice in CODICI_UMIDITA and umidita_finta(d["id"], numero):
                continue
            misure.append(f"{etichetta}: {numero} {extra.get('unit') or unita}")
    if "shelly" in d:
        pinze = sorted((k[1], v) for k, v in list(adesso_energia.items()) if k[0] == d["id"])
        if pinze:
            conf = leggi_json(FILE_ENERGIA, {})
            nomi, tipi = conf.get("nomi", {}), conf.get("tipi", {})
            righe = []
            for n, v in pinze:
                k = f"{d['id']}:{n}"
                fv, watt = tipi.get(k) == "fv", v["watt"]
                righe.append(("☀ " if fv else "") + f"{(nomi.get(k) or f'Canale {n + 1}').replace(':', ' ')}: "
                             + ("—" if watt is None else f"{round(abs(watt) if fv else watt, 1)} W"))
            misure = righe + [m for m in misure if not m.startswith("Potenza:")]
    if e_gateway(d, genitori, rete):
        tipo = "Gateway"
        figli_ok = any(s["agg"] and not s["errore"] for i, s in stati.items()
                       if i in di_connessione and di_connessione[i].principale["id"] == d["id"])
    else:
        tipo = "Zigbee" if e_sub(d, rete) else "Wi-Fi"
    if stato["errore"]:
        nota = stato["errore"]
    elif tipo == "Gateway":
        if figli_ok:
            nota = "In comunicazione"
        elif any(w.principale["id"] == d["id"] for w in lavoratori):
            nota = "Trovato, in attesa di risposta"
        elif leggi_json(FILE_IP, {}).get(d["id"]) or d.get("ip"):
            nota = "Trovato in rete, nessun dispositivo Zigbee collegato"
        else:
            nota = "Non trovato in rete"
    elif d["id"] not in di_connessione:
        nota = "Gateway non raggiungibile" if tipo == "Zigbee" else "Non trovato in rete"
    elif not stato["agg"]:
        nota = "In attesa di dati"
    elif stato.get("salvato"):
        nota = "Ultimo stato noto"
    else:
        nota = "Aggiornato alle " + orario(stato["agg"])
    if tipo == "Gateway":
        raggiungibile = figli_ok
    else:
        raggiungibile = bool(d["id"] in di_connessione and not stato["errore"]
                             and not stato.get("offline")
                             and (stato["agg"] or stato.get("offline") is False))
    if stato.get("offline"):
        nota = "Offline secondo il gateway"
    if muto(d["id"]):
        raggiungibile, nota = False, "Non risponde: controlla che sia alimentato"
    ip = leggi_json(FILE_IP, {}).get(d["id"], {}).get("ip") or d.get("ip", "")
    if d["id"] == COORDINATORE:
        raggiungibile = ponte.online
        nota = "In funzione" if ponte.online else "Zigbee2MQTT non risponde"
    elif "z2m" in d and not ponte.online:
        nota = "Zigbee2MQTT non risponde"
    indirizzo = d.get("node_id", "") if "z2m" in d and d["id"] != COORDINATORE else ""
    eta = (max(0, int(time.time() - stato["agg"]))
           if indirizzo and not interruttori and stato["agg"] else None)
    sentito = max(0, int(time.time() - stato["agg"])) if stato.get("agg") else None
    return {"luce": comandi_luce(d), "sentito": sentito, "muta": testina_muta(d["id"]), "eta": eta, "ritardo": in_ritardo(d, eta), "indirizzo": indirizzo, "senza_nome": bool(indirizzo) and d["z2m"]["nome"] == indirizzo,
            "z2m": "z2m" in d, "ripetitore": bool((d.get("z2m") or {}).get("ripetitore")), "segnale": segnali.get(d["id"]), "ok": raggiungibile, "id": d["id"], "nome": d.get("name", d["id"]), "tipo": tipo, "nota": nota,
            "ip": ip,
            "interruttori": interruttori, "misure": misure, "contatto": contatto, "movimento": movimento, "vibrazione": vibrazione,
            "tasto": scheda_tasto(d["id"]) if (mappa.get("129") or {}).get("code") == "button_action" else None,
            "ultimo_movimento": leggi_json(FILE_MOVIMENTI, {}).get(d["id"]) if movimento is not None or vibrazione is not None else None,
            "apertura": tipo_apertura(d) if contatto is not None else "",
            "genere": leggi_json(FILE_GENERI, {}).get(d["id"], ""),
            "testina": bool(dp_testina(d)), "valvola": stato_valvola(d["id"]), "situazione": situazione_valvola(d["id"], interruttori), "prova": prova_valvola(d["id"]), "diario": diario_testina(d["id"]), "impostabile": bool(voci_impostazioni(d) or ("z2m" not in d and "shelly" not in d and prese_di(d, rete))),
            "shelly": "shelly" in d, "prese": [] if "z2m" in d or "shelly" in d else [c for _, c in prese_di(d, rete)], "sensore": tipo != "Gateway" and solo_sensore(d, rete),
            "condizioni": condizioni(d, rete),
            "dati": [{"dp": dp, "codice": (mappa.get(dp) or {}).get("code", "sconosciuto"), "valore": str(v)[:60]}
                     for dp, v in sorted(stato["dps"].items(), key=lambda x: int(x[0]))],
            "gateway": (COORDINATORE if "z2m" in d else padri.get(d["id"])) if tipo == "Zigbee" else None}


# ---------------------------------------------------------------- segnale dei dispositivi (cloud Tuya)

def tacche(valore, tipo, giudizio):
    voti = {"excellent": 4, "good": 3, "fair": 2, "medium": 2, "poor": 1, "bad": 1, "weak": 1}
    if str(giudizio).strip().lower() in voti:
        return voti[str(giudizio).strip().lower()]
    soglie = (201, 150, 100) if tipo == "LQI" else (-60, -70, -80)
    return 1 + sum(valore >= s for s in soglie)


def misura_segnali():
    """Chiede a ogni dispositivo di misurare il segnale, poi legge le risposte dal cloud."""
    try:
        cloud = apri_cloud()
        rete = leggi_json(FILE_IP, {})
        with blocco:
            attesa = {i: "zigbee" if e_sub(d, rete) else "WiFi" for i, d in dispositivi.items() if "z2m" not in d and "shelly" not in d}
        inizio, rifiuto, letti = time.time(), "", 0
        for ident, genere in list(attesa.items()):
            r = cloud.cloudrequest("/v2.0/cloud/thing/signal/detection/issue", action="POST",
                                   post={"device_id": ident, "device_type": genere})
            try:
                controlla_risposta(r)
            except RuntimeError as e:
                rifiuto = str(e)
                del attesa[ident]
        for giro in (8, 10):             # i dispositivi rispondono dopo qualche secondo
            if not attesa:
                break
            time.sleep(giro)
            for ident, genere in list(attesa.items()):
                r = cloud.cloudrequest(f"/v2.0/cloud/thing/{ident}/{genere}/signal")
                x = r.get("result") if isinstance(r, dict) and r.get("success") else None
                x = (x[0] if x else None) if isinstance(x, list) else x
                try:
                    valore = int(x["signal"])
                except (TypeError, KeyError, ValueError):
                    continue
                tipo = str(x.get("indicatorType") or ("LQI" if genere == "zigbee" else "RSSI")).upper()
                segnali[ident] = {"valore": valore, "tipo": tipo, "ora": inizio,
                                  "tacche": tacche(valore, tipo, x.get("signalLevel"))}
                del attesa[ident]
                letti += 1
        if letti:
            FILE_SEGNALI.write_text(json.dumps(segnali), encoding="utf-8")
            misura["messaggio"] = f"Segnale letto da {letti} dispositivi."
        else:
            misura["messaggio"] = (f"Tuya non ha dato il segnale: {rifiuto}" if rifiuto
                                   else "Nessun dispositivo ha risposto. Riprova tra un minuto.")
    except Exception as e:
        misura["messaggio"] = f"Segnale non letto: {e}"
    finally:
        print(misura["messaggio"], flush=True)
        misura["numero"] += 1
        misura["in_corso"] = False


def avvia_misura():
    with blocco:
        if misura["in_corso"]:
            return
        misura["in_corso"] = True
    threading.Thread(target=misura_segnali, daemon=True).start()


def segui_segnali():
    time.sleep(40)                       # prima la scansione iniziale
    while True:
        if FILE_CLOUD.exists():
            avvia_misura()
        time.sleep(OGNI_SEGNALE)


# ---------------------------------------------------------------- termostato

CODICI_TEMPERATURA = ("va_temperature", "temp_current")
CODICI_UMIDITA = ("va_humidity", "humidity_value")


def letture(ident):
    """Temperatura, umidita di un dispositivo e se il dato e ancora affidabile."""
    d, stato = dispositivi.get(ident), stati.get(ident) or {}
    temp = umidita = None
    for dp, valore in (stato.get("dps") or {}).items():
        info = ((d or {}).get("mapping") or {}).get(dp) or {}
        if isinstance(valore, bool) or not isinstance(valore, (int, float)):
            continue
        numero = round(valore / 10 ** valori_mappa(info).get("scale", 0), 1)
        if info.get("code") in CODICI_TEMPERATURA:
            temp = numero
        elif info.get("code") in CODICI_UMIDITA and not umidita_finta(ident, numero):
            umidita = numero
    # dopo un riavvio i sensori Zigbee a pila tacciono a lungo: la loro ultima lettura vale ancora (se recente).
    # Quelle salvate di Zigbee2MQTT arrivano dalla chiavetta; quelle Tuya possono essere vecchie: si aspetta.
    vecchia = stato.get("salvato") and "z2m" not in (d or {})
    buono = bool(d and temp is not None and not stato.get("errore") and not stato.get("offline")
                 and not vecchia and stato.get("agg") and time.time() - stato["agg"] < SENSORE_MUTO)
    return temp, umidita, buono


def intervalli(fasce, ora):
    """Le fasce tradotte in (inizio, fine, gradi), da ieri a otto giorni avanti."""
    oggi, elenco = time.localtime(ora), []
    for scarto in range(-1, 9):
        def istante(testo, piu=0):
            h, m = (int(x) for x in testo.split(":"))
            return time.mktime((oggi.tm_year, oggi.tm_mon, oggi.tm_mday + scarto + piu, h, m, 0, 0, 0, -1))
        settimana = time.localtime(istante("12:00")).tm_wday
        for f in fasce:
            if settimana in f["giorni"]:
                elenco.append((istante(f["dalle"]), istante(f["alle"], int(f["alle"] <= f["dalle"])), f["temp"]))
    return elenco


def programmata(elenco, quando, base):
    attive = [(inizio, t) for inizio, fine, t in elenco if inizio <= quando < fine]
    return max(attive)[1] if attive else base


def obiettivo(z, ora):
    """(temperatura voluta, prossimo cambio) della stanza, contando anche il tocco sul monitor."""
    voluta, prossimo = obiettivo_programma(z, ora)
    if voluta is not None and acceso_dal_tocco(z, ora):
        voluta = max(voluta, z["tocco"]["temp"])      # il tocco scalda: non abbassa mai quello che c'era
    return voluta, prossimo


def acceso_dal_tocco(z, ora):
    tocco = z.get("tocco")
    return bool(tocco and ora < tocco["fino"])


def in_pausa(z, ora):
    """Spenta dal monitor mentre il programma la voleva accesa."""
    return ora < z.get("pausa", 0)


def senza_ritocchi(z):
    """Un comando nuovo cancella i ritocchi temporanei, a mano o dal monitor."""
    for chiave in ("forzata", "tocco", "pausa"):
        z.pop(chiave, None)


def obiettivo_programma(z, ora):
    """(temperatura voluta, prossimo cambio) della stanza. None = spenta."""
    if z["modo"] == "spento":
        return None, None
    if z["modo"] == "manuale":
        return z["manuale"], None
    elenco, base = intervalli(z["fasce"], ora), z.get("base", z["manuale"])
    adesso = programmata(elenco, ora, base)
    prossimo = None
    for quando in sorted({x for i in elenco for x in i[:2] if x > ora}):
        dopo = programmata(elenco, quando, base)
        if dopo != adesso:
            prossimo = (quando, dopo)
            break
    forzata = z.get("forzata")
    if forzata and ora < forzata["fino"]:      # ritocco a mano, vale fino al prossimo cambio
        return forzata["temp"], prossimo
    return adesso, prossimo


def regime(z):
    """Le impostazioni che valgono per la stanza: quelle di Casa in centralizzato, altrimenti le sue."""
    return termostato["casa"] if termostato["centralizzato"] else z


def riferimento():
    """In centralizzato la stanza che comanda tutta la casa (None se non ce n'e una scelta)."""
    if not termostato["centralizzato"]:
        return None
    return next((z for z in termostato["zone"] if z.get("centrale")), None)


propri = {}       # id stanza -> la sua temperatura e sotto quella voluta


def richiesta_normale(z, ora):
    """La stanza e sotto la temperatura voluta? Nel mezzo resta com'era."""
    temp, _, buono = letture(z["sensore"])
    voluta, _ = obiettivo(regime(z), ora)
    ident = z["id"]
    if not termostato["attivo"] or voluta is None or not buono or in_pausa(regime(z), ora):
        propri[ident] = False
    elif temp <= voluta - MARGINE:
        propri[ident] = True
    elif temp >= voluta:
        propri[ident] = False
    return propri.get(ident, False)


def chiede_caldo(z, ora):
    temp, _, buono = letture(z["sensore"])
    ident, rif = z["id"], riferimento()
    normali[ident] = richiesta_normale(z, ora)
    if rif and rif["id"] != ident:
        # centralizzato: la caldaia la decide il riferimento; una stanza gia calda resta comunque ferma
        normali[ident] = richiesta_normale(rif, ora) and normali[ident]
    # l'antigelo vale sempre, anche a termostato spento: parte sotto i 7 gradi e smette mezzo grado sopra
    if not termostato["antigelo"] or not buono or temp >= TEMP_ANTIGELO + 0.5:
        gelo[ident] = False
    elif temp < TEMP_ANTIGELO:
        gelo[ident] = True
    prima = chiedono.get(ident, False)
    chiedono[ident] = normali.get(ident, False) or gelo.get(ident, False)
    if chiedono[ident] != prima and buono and not (rif and rif["id"] != ident) and (z.get("chiama", True) or z["rele"] or z.get("testine")):
        gradi = lambda t: f"{t:.1f}".replace(".", ",") + "°"
        annota("termostato", f"{z['nome']}: " + (f"chiede caldo ({gradi(temp)})" if chiedono[ident] else f"non chiede più caldo ({gradi(temp)})"))
    return chiedono[ident]


def antigelo_fuori():
    """Il sensore esterno: sotto i 7 gradi accende la caldaia, mezzo grado sopra la lascia."""
    ident = termostato["gelo_sensore"]
    temp, _, buono = letture(ident) if ident else (None, None, False)
    if not termostato["antigelo"] or not buono or temp >= TEMP_ANTIGELO + 0.5:
        gelo_fuori["attivo"] = False
    elif temp < TEMP_ANTIGELO:
        gelo_fuori["attivo"] = True
    return gelo_fuori["attivo"]


def voluti_rele(ora):
    """"id:dp" -> acceso o spento, per tutti i rele che il termostato comanda."""
    voluti, caldaia, con_valvole = {}, False, False
    for z in termostato["zone"]:
        caldo = chiede_caldo(z, ora)
        chiama = caldo and (z.get("chiama", True) or bool(gelo.get(z["id"])))
        caldaia = caldaia or chiama
        con_valvole = con_valvole or (chiama and bool(z.get("testine") or any(r["quando"] == "freddo" for r in z["rele"])))
        buono = letture(z["sensore"])[2]
        for r in z["rele"]:
            acceso = caldo if r["quando"] == "freddo" else (termostato["attivo"] and buono and not caldo)
            chiave = f"{r['id']}:{r['dp']}"
            voluti[chiave] = voluti.get(chiave, False) or acceso
    if not caldaia:
        richiesta_caldaia["da"] = None
    elif richiesta_caldaia["da"] is None:
        richiesta_caldaia["da"] = ora
        if con_valvole and termostato["ritardo"]:      # scatta all'ora giusta, senza aspettare il giro dopo
            sveglia = threading.Timer(termostato["ritardo"] + 0.2, regola_termostato)
            sveglia.daemon = True
            sveglia.start()
    # le valvole sono lente: la caldaia aspetta che si aprano
    pronta = caldaia and (not con_valvole or ora - richiesta_caldaia["da"] >= termostato["ritardo"])
    fuori = antigelo_fuori()                 # non aspetta valvole: serve alla caldaia stessa
    for r in termostato["caldaia"]:
        chiave = f"{r['id']}:{r['dp']}"
        voluti[chiave] = voluti.get(chiave, False) or pronta or fuori
    return voluti


def dp_testina(d):
    """Se il dispositivo e una testina termostatica: codice -> (dp, limiti). Altrimenti None."""
    voci = {i.get("code"): (dp, valori_mappa(i)) for dp, i in ((d or {}).get("mapping") or {}).items()}
    return voci if "temp_set" in voci and "temp_current" in voci else None


def limiti_testina(voci):
    """(scala, minimo, massimo, passo) del valore temp_set, nelle unita del dispositivo."""
    v = voci["temp_set"][1]
    scala = 10 ** v.get("scale", 0)
    return scala, v.get("min", 5 * scala), v.get("max", 30 * scala), v.get("step") or 1


def comandi_testina(ident, aperta):
    """I valori da scrivere sulla testina. Aperta a 30 gradi, chiusa al minimo: decide il sensore della stanza."""
    voci = dp_testina(dispositivi.get(ident))
    if not voci:
        return []
    scala, basso, alto, passo = limiti_testina(voci)
    grezzo = min(alto, 30 * scala) if aperta else basso
    comandi = []
    if "mode" in voci and "manual" in (voci["mode"][1].get("range") or []):
        comandi.append((voci["mode"][0], "manual"))     # altrimenti seguirebbe il suo programma
    if "switch" in voci:
        comandi.append((voci["switch"][0], True))
    comandi.append((voci["temp_set"][0], int(grezzo)))
    return comandi


def regola_testine(ora):
    volute = {}
    for z in termostato["zone"]:
        if termostato["attivo"] or gelo.get(z["id"]):
            for ident in z.get("testine", []):
                volute[ident] = volute.get(ident, False) or bool(chiedono.get(z["id"]))
    if spegnimento.is_set():                            # il sistema si spegne: non le lascia aperte
        volute = dict.fromkeys(volute, False)
    nostre = set(termostato["testine"])
    for ident in nostre - set(volute):
        volute[ident] = False                           # non piu comandata: la richiude
    ancora = set()
    for ident, aperta in volute.items():
        if in_prova(ident) and not spegnimento.is_set():
            if ident in nostre:
                ancora.add(ident)
            continue
        attiva = any(ident in z.get("testine", []) and (termostato["attivo"] or gelo.get(z["id"])) for z in termostato["zone"])
        w = di_connessione.get(ident)
        stato = stati.get(ident, {})
        cambiato = voluto_testina.get(ident) != aperta      # richiesta nuova: i gradi si mandano comunque
        voci = dp_testina(dispositivi.get(ident))
        diversi = [(dp, v) for dp, v in comandi_testina(ident, aperta)
                   if stato.get("dps", {}).get(dp) != v or (cambiato and voci and dp == voci["temp_set"][0])]
        if attiva or (diversi or not w or stato.get("errore")) and ident in dispositivi:
            ancora.add(ident)
        if not w or stato.get("errore"):
            continue
        voluto_testina[ident] = aperta
        if cambiato:
            for dp, _ in diversi:
                comando_dato.pop(f"{ident}:{dp}", None)
        sblocca_testina(ident, aperta, forza=cambiato)
        for dp, v in diversi:
            ultimo = comando_dato.get(f"{ident}:{dp}")
            volte = ultimo[2] if ultimo and ultimo[0] == v and len(ultimo) > 2 else 0
            # a batteria: un comando puo perdersi. Si riprova presto qualche volta, poi con calma
            if not ultimo or ultimo[0] != v or time.time() - ultimo[1] > (RIPETI_PRESTO if volte < RIPETI_VOLTE else RIPETI_POI):
                comando_dato[f"{ident}:{dp}"] = (v, time.time(), volte + 1)
                print(f"TERMOSTATO testina {dispositivi[ident].get('name')}: dp {dp} = {v}", flush=True)
                w.comandi.put((ident, dp, v))
    if ancora != nostre:
        termostato["testine"] = sorted(ancora)
        salva_termostato()


spegnimento = threading.Event()      # il Raspberry si sta spegnendo: niente deve restare acceso


def regola_termostato():
    with blocco:
        voluti = voluti_rele(time.time())
        regola_testine(time.time())
        segna_richieste(voluti, time.time())
        interroga_rele(time.time())
        nostri = set(termostato["comandati"])
        if spegnimento.is_set():
            voluti = {f"{r['id']}:{r['dp']}": False for r in termostato["caldaia"]}
        elif not termostato["attivo"]:
            # spento: comanda solo quello che serve all'antigelo...
            voluti = {k: True for k, v in voluti.items() if v}
        for chiave in nostri - set(voluti):
            voluti[chiave] = False       # ...ma richiude quello che aveva acceso lui
        ancora = set()
        for chiave, acceso in voluti.items():
            ident, dp = chiave.rsplit(":", 1)
            attuale = stati.get(ident, {}).get("dps", {}).get(dp)
            w = di_connessione.get(ident)
            if in_prova(ident) and not spegnimento.is_set() and not any(r["id"] == ident and r["dp"] == dp for r in termostato["caldaia"]):
                mancato.pop(chiave, None)
                if chiave in nostri:
                    ancora.add(chiave)
                continue
            if acceso:
                ancora.add(chiave)
            if w and not stati.get(ident, {}).get("errore") and attuale == acceso:
                mancato.pop(chiave, None)
            else:
                mancato.setdefault(chiave, time.time())
            if not w or stati.get(ident, {}).get("errore") or not isinstance(attuale, bool):
                if chiave in nostri:
                    ancora.add(chiave)   # non raggiungibile: ci riprova quando torna
                continue
            if attuale == acceso:
                continue
            if chiave in nostri:
                ancora.add(chiave)       # resta da controllare finche non risponde
            ultimo = comando_dato.get(chiave)
            if not ultimo or ultimo[0] != acceso or time.time() - ultimo[1] > 30:
                comando_dato[chiave] = (acceso, time.time())
                print(f"TERMOSTATO {dispositivi.get(ident, {}).get('name')} -> {'acceso' if acceso else 'spento'}", flush=True)
                w.comandi.put((ident, dp, acceso))
        for chiave in set(mancato) - set(voluti):
            mancato.pop(chiave)
        if ancora != nostri:
            termostato["comandati"] = sorted(ancora)
            salva_termostato()


storico_temp = leggi_json(FILE_STORICO_TEMP, {})


def annota_temperature(ora):
    """Ricorda la temperatura di oggi di ogni sensore: la disegna lo stile La giornata."""
    t = time.localtime(ora)
    giorno, minuto = time.strftime("%Y-%m-%d", t), t.tm_hour * 60 + t.tm_min
    if storico_temp.get("giorno") != giorno:
        storico_temp.clear()
        storico_temp.update(giorno=giorno, punti={})
    sensori = {z["sensore"] for z in termostato["zone"]}
    sensori |= {k for k, d in list(dispositivi.items()) if not dp_testina(d)
                and any((i or {}).get("code") in CODICI_TEMPERATURA for i in (d.get("mapping") or {}).values())}
    nuovi = False
    for ident in sensori:
        temp, _, buono = letture(ident)
        punti = storico_temp["punti"].get(ident, [])
        if buono and (not punti or abs(minuto - punti[-1][0]) >= PASSO_STORICO):
            storico_temp["punti"][ident] = punti + [[minuto, temp]]
            nuovi = True
    if nuovi:
        FILE_STORICO_TEMP.write_text(json.dumps(storico_temp), encoding="utf-8")


def temperature_di_oggi(ident, ora):
    if storico_temp.get("giorno") != time.strftime("%Y-%m-%d", time.localtime(ora)):
        return []
    return storico_temp.get("punti", {}).get(ident, [])


def fasce_di_oggi(z, ora):
    """[[minuto, gradi]]: da che ora vale ogni temperatura del programma di oggi."""
    if z["modo"] != "programma":
        return []
    t = time.localtime(ora)

    def alle(minuti):
        return time.mktime((t.tm_year, t.tm_mon, t.tm_mday, 0, minuti, 0, 0, 0, -1))

    elenco, base = intervalli(z["fasce"], ora), z.get("base", z["manuale"])
    inizio, fine = alle(0), alle(1440)
    passi = []
    for quando in sorted({inizio} | {x for i in elenco for x in i[:2] if inizio < x < fine}):
        gradi, m = programmata(elenco, quando, base), time.localtime(quando)
        if not passi or passi[-1][1] != gradi:
            passi.append([m.tm_hour * 60 + m.tm_min, gradi])
    return passi


def segui_termostato():
    time.sleep(20)               # prima devono arrivare gli stati veri
    while True:
        try:
            regola_termostato()
            with blocco:
                annota_temperature(time.time())
        except Exception as e:
            print("Errore nel termostato:", repr(e), flush=True)
        time.sleep(5)


def salva_termostato():
    FILE_TERMOSTATO.write_text(json.dumps(termostato, indent=2), encoding="utf-8")


def separa_antigelo(x):
    """Prima antigelo (e spento) erano modi: ora e un tasto a parte. Chi lo usava resta a 7 gradi."""
    if x.get("modo") not in MODI:
        x.update(modo="manuale", manuale=TEMP_ANTIGELO, antigelo=True)
    x.setdefault("antigelo", False)


def converti_fasce(x):
    """Prima ogni fascia era un cambio ("dalle 9 in poi 18 gradi"): ora ha inizio, fine e giorni scelti."""
    vecchie = [f for f in x.get("fasce", []) if "ora" in f]
    if not vecchie:
        x.setdefault("base", 17 if x.get("fasce") else x.get("manuale", 17))
        return
    cambi = []                                  # (minuto della settimana, gradi)
    for g in range(7):
        for f in vecchie:
            if f["giorni"] == "tutti" or (f["giorni"] == "weekend") == (g >= 5):
                h, m = (int(n) for n in f["ora"].split(":"))
                cambi.append((g * 1440 + h * 60 + m, f["temp"]))
    cambi.sort()
    base = ([t for m, t in cambi if m <= 180] or [cambi[-1][1]])[-1]      # la temperatura delle 3 di notte
    testo = lambda m: f"{m % 1440 // 60:02d}:{m % 60:02d}"
    uguali = {}
    for i, (inizio, temp) in enumerate(cambi):
        fine = cambi[i + 1][0] if i + 1 < len(cambi) else cambi[0][0] + 10080
        if temp == base or fine == inizio:
            continue
        pezzi = [(inizio, fine)]
        if fine - inizio > 1440:                # piu di un giorno: si spezza a mezzanotte
            tagli = [inizio] + list(range((inizio // 1440 + 1) * 1440, fine, 1440)) + [fine]
            pezzi = list(zip(tagli, tagli[1:]))
        for a, b in pezzi:
            uguali.setdefault((testo(a), testo(b), temp), set()).add(a // 1440 % 7)
    x["base"] = base
    x["fasce"] = [{"giorni": sorted(g), "dalle": d, "alle": a, "temp": t} for (d, a, t), g in sorted(uguali.items())]


def sistema_termostato(salvato):
    """Adegua i dati salvati dalle versioni precedenti."""
    zone, casa = termostato["zone"], termostato["casa"]
    if not salvato.get("subito"):       # dalla 0.1.2 il rele della caldaia scatta subito: via i 3 minuti di prima
        if salvato.get("ritardo") == 3:
            termostato["ritardo"] = 0
        termostato["subito"] = True
    if not salvato.get("secondi"):      # dalla 0.1.6 il ritardo e in secondi, prima era in minuti
        termostato["ritardo"] = termostato["ritardo"] * 60
        termostato["secondi"] = True
    for z in zone:
        z.setdefault("testine", [])
        for r in z["rele"]:
            r.setdefault("tipo", "rele")
    centrale = next((z for z in zone if z.get("centrale")), None)
    if "casa" not in salvato and centrale:
        separa_antigelo(centrale)
        casa = termostato["casa"] = {"modo": centrale["modo"], "manuale": centrale["manuale"], "antigelo": centrale["antigelo"],
                                     "fasce": [dict(f) for f in centrale["fasce"]] or [dict(f) for f in FASCE_CASA]}
    for x in zone + [casa]:
        converti_fasce(x)
    if "centralizzato" in salvato:
        return
    # prima ogni stanza sceglieva se seguire Casa e l'antigelo era per gruppo: ora valgono per tutti
    for x in zone + [casa]:
        separa_antigelo(x)
    termostato["centralizzato"] = all(z.get("segue") for z in zone)
    termostato["antigelo"] = any(x["antigelo"] for x in zone + [casa])
    for z in zone:
        if z.get("segue") and not termostato["centralizzato"]:     # continua a fare quello che faceva Casa
            if not z["fasce"]:
                z.update(fasce=[dict(f) for f in casa["fasce"]], base=casa["base"])
            z.update(modo=casa["modo"], manuale=casa["manuale"])
    for x in zone + [casa]:
        x.pop("segue", None)
        x.pop("antigelo", None)


SONDA_OGNI, SONDA_ATTESA, ESEGUI_ATTESA = 30, 12, 20   # secondi
sonde = {}       # id -> {"prima": domanda ancora senza risposta, "ultima": ultima domanda}
avvisati = set()     # chi e gia segnato nel registro come muto
mancato = {}     # "id:dp" -> da quando il rele non fa quello che gli si chiede


chiesto_da = {}      # "id:dp" -> da quando il rele deve stare acceso


def va_interrogato(ident):
    """Alimentato dalla rete e con un interruttore: gli si puo chiedere come sta."""
    z2m = (dispositivi.get(ident) or {}).get("z2m") or {}
    return bool(z2m.get("rete_elettrica") and ponte.online and any(r[1] == "uguale" for r in z2m["leggi"].values()))


def segna_richieste(voluti, ora):
    """Appena un rele deve accendersi lo si interroga subito: la fiammella aspetta la sua risposta."""
    for chiave, acceso in voluti.items():
        if acceso and chiave not in chiesto_da:
            chiesto_da[chiave] = ora
            s = sonde.get(chiave.rsplit(":", 1)[0])
            if s:
                s["ultima"] = 0
    for chiave in [k for k in chiesto_da if not voluti.get(k)]:
        del chiesto_da[chiave]


def confermato(chiave):
    """Il rele ha detto davvero di essere acceso, da quando glielo si e chiesto."""
    ident, dp = chiave.rsplit(":", 1)
    da, stato = chiesto_da.get(chiave), stati.get(ident) or {}
    if da is None or rele_guasto(ident, dp) or stato.get("dps", {}).get(dp) is not True:
        return False
    return not va_interrogato(ident) or (stato.get("agg") or 0) >= da


def interroga_rele(ora):
    """Un rele staccato continua a mostrare l'ultimo stato: ogni tanto gli si chiede come sta."""
    # tutto cio che e alimentato dalla rete e ha un interruttore
    for ident in list(dispositivi):
        if ident in sonde and muto(ident) != (ident in avvisati):
            nome = dispositivi.get(ident, {}).get("name", ident)
            avvisati.symmetric_difference_update({ident})
            annota("avvisi", f"{nome} non risponde" if ident in avvisati else f"{nome} è tornato a rispondere")
        d = dispositivi.get(ident) or {}
        z2m = d.get("z2m") or {}
        if not z2m.get("rete_elettrica") or not ponte.online or not any(r[1] == "uguale" for r in z2m["leggi"].values()):
            sonde.pop(ident, None)
            continue
        s = sonde.setdefault(ident, {"prima": None, "ultima": 0})
        if ora - s["ultima"] < SONDA_OGNI:
            continue
        if s["prima"] is None or (stati.get(ident, {}).get("agg") or 0) >= s["prima"]:
            s["prima"] = ora
        s["ultima"] = ora
        chiavi = [k for k, r in z2m["leggi"].items() if r[1] == "uguale"]
        ponte.mqtt.pubblica(f"{Z2M}{z2m['nome']}/get", {k: "" for k in chiavi})


def muto(ident):
    """Gli si e chiesto come sta e non ha risposto."""
    s = sonde.get(ident) or {}
    return bool(s.get("prima")) and (stati.get(ident, {}).get("agg") or 0) < s["prima"] and time.time() - s["prima"] > SONDA_ATTESA


def rele_guasto(ident, dp):
    """Non raggiungibile, muto, oppure non ha eseguito l'ultimo comando."""
    ora, stato = time.time(), stati.get(ident) or {}
    da = mancato.get(f"{ident}:{dp}")
    return bool(ident not in di_connessione or stato.get("errore") or stato.get("offline") or muto(ident)
                or (da and ora - da > ESEGUI_ATTESA))


def riscontro(ident):
    """(aperta/chiusa, percentuale) come li dichiara la testina; None se non lo dice."""
    mappa = (dispositivi.get(ident) or {}).get("mapping") or {}
    valori = stati.get(ident, {}).get("dps", {})
    detto = {i.get("code"): valori.get(dp) for dp, i in mappa.items()}
    percento = detto.get("valve_percent") if isinstance(detto.get("valve_percent"), int) else None
    valvola = str(detto.get("valve_state")).lower()
    if valvola in ("open", "closed"):
        return valvola == "open", percento
    if percento is not None:
        return percento > 0, percento
    lavora = str(detto.get("running_state")).lower()
    return (lavora == "heat" if lavora in ("heat", "idle") else None), None


def stanze_valvola(ident):
    """Le stanze che hanno questa valvola: se ce n'e almeno una, la comanda solo il termostato."""
    return [z["nome"] for z in termostato["zone"]
            if ident in z.get("testine", []) or any(r["id"] == ident for r in z["rele"])]


attese = {}   # id valvola -> (aperta o chiusa richiesta, da quando si aspetta il riscontro)


def situazione_valvola(ident, interruttori):
    """Aperta o chiusa, chi l'ha deciso e se la testina l'ha saputo: quello che si mostra nel pannello."""
    testina = bool(dp_testina(dispositivi.get(ident)))
    if not testina and (leggi_json(FILE_GENERI, {}).get(ident) != "valvola" or len(interruttori) != 1):
        return None
    zone = [z for z in termostato["zone"] if ident in z.get("testine", [])
            or any(r["id"] == ident and r["quando"] == "freddo" for r in z["rele"])]
    attive = [z for z in zone if termostato["attivo"] or gelo.get(z["id"])]
    chiedono_ora = [z["nome"] for z in attive if chiedono.get(z["id"])]
    voce, conferma, fonte = in_prova(ident), None, "rele"
    detto = stato_valvola(ident) if testina else None
    richiesta, chi = None, None
    if voce:
        richiesta, chi = voce[1], "mano"
    elif testina and attive and ident in voluto_testina:
        richiesta, chi = voluto_testina[ident], "termostato"
    if testina:
        if richiesta is not None:
            voci = dp_testina(dispositivi.get(ident))
            scala, basso, alto = limiti_testina(voci)[:3]
            grezzo = stati.get(ident, {}).get("dps", {}).get(voci["temp_set"][0])
            if isinstance(grezzo, int):
                conferma = grezzo >= min(alto, 30 * scala) if richiesta else grezzo <= max(basso, 5 * scala)
        if detto["confermata"]:                 # la testina dice com'e messa la valvola
            aperta, fonte = detto["aperta"], "testina"
        else:
            aperta, fonte = richiesta if conferma else detto["aperta"], "comando"
    else:
        aperta, chi = interruttori[0]["acceso"], chi or ("termostato" if attive else None)
    perso = non_consegnati.get(ident)
    # in movimento: finche la valvola non dice di essere arrivata dove le e stato chiesto. Che la testina
    # ripeta i gradi appena spediti non basta (Zigbee2MQTT lo fa subito), se dice anche dov'e la valvola
    in_moto, da_quanto, stato = None, 0, stati.get(ident, {})
    if richiesta is not None and ident in di_connessione and not (stato.get("errore") or stato.get("offline")):
        if testina and detto["confermata"]:
            arrivata = detto["aperta"] == richiesta
        else:
            arrivata = conferma is True if testina else aperta == richiesta
        if not arrivata:
            in_moto = richiesta
    if in_moto is None:
        attese.pop(ident, None)
    else:
        if ident not in attese or attese[ident][0] != in_moto:
            attese[ident] = (in_moto, time.time())
        da_quanto = int(time.time() - attese[ident][1])
    return {"in_moto": in_moto, "da_quanto": da_quanto,
            "aperta": aperta, "richiesta": richiesta, "chi": chi, "conferma": conferma, "fonte": fonte,
            "non_consegnato": perso if perso and conferma is not True and time.time() - perso < 600 else None,
            "gradi": detto["gradi"] if detto else None, "percento": detto["percento"] if detto else None,
            "stanze": [z["nome"] for z in zone], "associata": stanze_valvola(ident), "chiedono": chiedono_ora, "spento": bool(zone) and not attive}


def stato_valvola(ident):
    """Aperta o chiusa: dal riscontro se la testina lo da, altrimenti da come e impostata (30 aperta, 5 chiusa)."""
    voci = dp_testina(dispositivi.get(ident))
    if not voci:
        return None
    scala, basso, alto = limiti_testina(voci)[:3]
    valore = stati.get(ident, {}).get("dps", {}).get(voci["temp_set"][0])
    if not isinstance(valore, int):
        valore = None
    vera, percento = riscontro(ident)
    aperta = vera
    if aperta is None and valore is not None:
        if valore >= min(alto, 30 * scala):
            aperta = True
        elif valore <= max(basso, 5 * scala):
            aperta = False
    return {"aperta": aperta, "gradi": None if valore is None else valore / scala,
            "confermata": vera is not None, "percento": percento}


def attuatori(z):
    """Valvole, fan coil e testine della stanza, con il loro stato di adesso."""
    elenco = []
    for r in z["rele"]:
        d = dispositivi.get(r["id"]) or {}
        valore = stati.get(r["id"], {}).get("dps", {}).get(r["dp"])
        guasto = rele_guasto(r["id"], r["dp"])
        elenco.append({"tipo": r.get("tipo", "rele"), "nome": d.get("name", "relè eliminato"), "guasto": guasto,
                       "acceso": valore if isinstance(valore, bool) and not guasto else None})
    for ident in z.get("testine", []):
        d = dispositivi.get(ident) or {}
        v = stato_valvola(ident) or {}
        stato = stati.get(ident, {})
        guasto = bool(ident not in di_connessione or stato.get("errore") or stato.get("offline") or testina_muta(ident))
        movimento = None if guasto or not v else (situazione_valvola(ident, []) or {}).get("in_moto")
        elenco.append({"tipo": "testina", "nome": d.get("name", "testina eliminata"), "guasto": guasto, "moto": movimento,
                       "acceso": None if guasto else v.get("aperta"), "gradi": v.get("gradi"),
                       "confermata": bool(v.get("confermata")) and not guasto, "percento": None if guasto else v.get("percento")})
    return elenco


def stato_termostato():
    ora, zone = time.time(), []
    attivo = termostato["attivo"]
    for z in termostato["zone"]:
        temp, umidita, buono = letture(z["sensore"])
        r = regime(z)
        voluta, prossimo = obiettivo(r, ora)
        d = dispositivi.get(z["sensore"])
        zone.append(dict(z, modo=r["modo"], segue=termostato["centralizzato"], gelo=bool(gelo.get(z["id"])), temp=temp, umidita=umidita, buono=buono, obiettivo=voluta,
                         nome_sensore=(d or {}).get("name", "sensore eliminato"), attuatori=attuatori(z),
                         scalda=bool(chiedono.get(z["id"]) and (z.get("chiama", True) or z["rele"] or z["testine"] or gelo.get(z["id"]))),
                         chiama=z.get("chiama", True),
                         prossimo=[prossimo[0], prossimo[1]] if prossimo else None))
    voluta, prossimo = obiettivo(termostato["casa"], ora)
    rif = next((z for z in zone if z.get("centrale")), None) or {}
    casa = dict(termostato["casa"], obiettivo=voluta, prossimo=[prossimo[0], prossimo[1]] if prossimo else None,
                temp=rif.get("temp"), umidita=rif.get("umidita"), riferimento=rif.get("nome"),
                scalda=termostato["centralizzato"] and any(z["scalda"] and (z["chiama"] or z["gelo"]) for z in zone))
    chiede = any(z["scalda"] and (z["chiama"] or z["gelo"]) for z in zone)
    da = richiesta_caldaia["da"]
    valvole = any(z["scalda"] and (z["testine"] or any(x["quando"] == "freddo" for x in z["rele"])) for z in zone)
    attesa = bool(termostato["ritardo"] and chiede and valvole and (da is None or ora - da < termostato["ritardo"]))
    ident = termostato["gelo_sensore"]
    temp, _, buono = letture(ident) if ident else (None, None, False)
    esterno = {"id": ident, "nome": (dispositivi.get(ident) or {}).get("name", "sensore eliminato") if ident else "",
               "temp": temp, "buono": buono, "attivo": gelo_fuori["attivo"]}
    # i sensori di temperatura senza stanza: stessa scheda, nascono stanza al primo tocco
    usati = {ident} | {z["sensore"] for z in termostato["zone"]} | {t for z in termostato["zone"] for t in z["testine"]}
    usati |= set(termostato.get("nascosti", []))
    liberi = []
    for k, d in list(dispositivi.items()):
        if k in usati or dp_testina(d) or not any((i or {}).get("code") in CODICI_TEMPERATURA for i in (d.get("mapping") or {}).values()):
            continue
        t, u, ok = letture(k)
        liberi.append({"id": "s:" + k, "sensore": k, "nome": d.get("name", k), "nome_sensore": d.get("name", k), "temp": t, "umidita": u,
                       "buono": ok, "obiettivo": 20, "modo": "manuale", "segue": False, "gelo": False, "scalda": False, "chiama": False,
                       "attuatori": [], "guasto": [], "rele": [], "testine": [], "prossimo": None, "centrale": False, "libera": True})
    caldaia_muta = [(dispositivi.get(r["id"]) or {}).get("name", "relè eliminato") for r in termostato["caldaia"] if rele_guasto(r["id"], r["dp"])]
    caldaia = [f"{r['id']}:{r['dp']}" for r in termostato["caldaia"]]
    caldaia_accesa = bool(caldaia) and all(confermato(k) for k in caldaia)
    for z in zone:
        z["guasto"] = [a["nome"] for a in z["attuatori"] if a["guasto"]] + (caldaia_muta if z["scalda"] and z["chiama"] else [])
        suoi = [f"{r['id']}:{r['dp']}" for r in z["rele"]]
        z["fiamma"] = bool(z["scalda"] and (caldaia_accesa or not (z["chiama"] or z["gelo"]))
                           and all(confermato(k) for k in suoi if k in chiesto_da)
                           and (z["chiama"] or z["gelo"] or any(k in chiesto_da for k in suoi) or z["testine"]))
    casa["fiamma"] = casa["scalda"] and any(z["fiamma"] for z in zone)
    if aspetto()["termo"] == "giornata":
        for z in zone + liberi:
            z["giorno"] = [] if z.get("libera") else fasce_di_oggi(regime(z), ora)
            z["storico"] = temperature_di_oggi(z["sensore"], ora)
        suo = next((z["sensore"] for z in zone if z.get("centrale")), None)
        casa["giorno"], casa["storico"] = fasce_di_oggi(termostato["casa"], ora), temperature_di_oggi(suo, ora)
    return {"liberi": liberi, "esterno": esterno, "caldaia_muta": caldaia_muta, "caldaia_accesa": caldaia_accesa, "attivo": attivo, "centralizzato": termostato["centralizzato"], "antigelo": termostato["antigelo"], "caldaia": termostato["caldaia"], "accesa": (chiede and not attesa) or gelo_fuori["attivo"], "attesa": attesa,
            "chiedono": sum(z["scalda"] for z in zone), "ritardo": termostato["ritardo"], "casa": casa, "zone": zone}


# ---------------------------------------------------------------- rete e orologio della Raspberry

# programma di proprieta di root, installato una volta con abilita-sistema.sh
AIUTANTE = Path("/usr/local/sbin/casahub-sistema")
ATTESA_RETE = Path("/run/casahub-rete.json")
NTP_PREDEFINITI = "ntp1.inrim.it ntp2.inrim.it"
NTP_OGNI = (0, 15, 30, 60, 360)         # minuti fra due sincronizzazioni; 0 = automatico


def aiutante_aggiornato(serve=2):
    try:
        trovata = re.search(r"VERSIONE_AIUTANTE = (\d+)", AIUTANTE.read_text(encoding="utf-8"))
        return bool(trovata) and int(trovata.group(1)) >= serve
    except (OSError, AttributeError):
        return False


def file_sistema(percorso):
    try:
        return Path(percorso).read_text(encoding="utf-8").strip()
    except (OSError, ValueError):
        return ""


def leggi_comando(*comando):
    try:
        r = subprocess.run(comando, capture_output=True, text=True, timeout=10)
        return r.stdout.strip() if r.returncode == 0 else ""
    except (OSError, subprocess.SubprocessError):
        return ""


def sistema(*argomenti):
    """Chiede un'operazione da amministratore all'aiutante."""
    if not AIUTANTE.exists():
        raise HTTPException(409, "Prima abilita le impostazioni di sistema (vedi le istruzioni nella pagina)")
    try:
        r = subprocess.run(["sudo", "-n", str(AIUTANTE), *argomenti], capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.SubprocessError) as e:
        raise HTTPException(502, f"Comando non riuscito: {e}")
    if r.returncode:
        raise HTTPException(502, (r.stderr or r.stdout).strip()[-200:] or "Comando non riuscito")
    return r.stdout


def stato_rete():
    info = {"abilitato": AIUTANTE.exists(), "interfaccia": "", "connessione": "", "metodo": "",
            "ip": "", "prefisso": 24, "gateway": "", "dns": "", "in_attesa": leggi_json(ATTESA_RETE, None),
            "mac": "", "velocita": "", "nome": os.uname().nodename}
    try:
        strada = json.loads(leggi_comando("ip", "-j", "-4", "route", "show", "default") or "[]")[0]
        info.update(interfaccia=strada["dev"], gateway=strada.get("gateway", ""))
        for x in json.loads(leggi_comando("ip", "-j", "-4", "addr", "show", "dev", strada["dev"]))[0]["addr_info"]:
            info.update(ip=x["local"], prefisso=x["prefixlen"])
            break
    except (ValueError, IndexError, KeyError):
        pass
    if info["interfaccia"]:
        base = "/sys/class/net/" + info["interfaccia"]
        info["mac"] = file_sistema(base + "/address").upper()
        velocita = file_sistema(base + "/speed")             # il Wi-Fi non la dichiara
        info["velocita"] = velocita + " Mbit/s" if velocita.isdigit() else ""
        info["connessione"] = leggi_comando("nmcli", "-g", "GENERAL.CONNECTION", "device", "show", info["interfaccia"])
    if info["connessione"]:
        info["metodo"] = leggi_comando("nmcli", "-g", "ipv4.method", "connection", "show", info["connessione"])
    dns = leggi_comando("nmcli", "-g", "IP4.DNS", "device", "show", info["interfaccia"]) if info["interfaccia"] else ""
    info["dns"] = ", ".join(x.strip() for x in dns.split("|") if x.strip())
    return info


def fusi_orari():
    try:
        righe = Path("/usr/share/zoneinfo/zone1970.tab").read_text(encoding="utf-8").splitlines()
    except OSError:
        return ["Europe/Rome"]
    return sorted({r.split("\t")[2] for r in righe if r and not r.startswith("#")} | {"Europe/Rome"})


app = FastAPI(title="Casa")


# ---------------------------------------------------------------- password del pannello

errori_accesso = {"volte": 0, "blocco_fino": 0}


def scrivi_riservato(percorso, dati):
    """Salva un file leggibile solo dal proprio utente."""
    descrittore = os.open(percorso, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(descrittore, "w", encoding="utf-8") as f:
        json.dump(dati, f, indent=2)
    os.chmod(percorso, 0o600)


def impronta(password, sale):
    return hashlib.pbkdf2_hmac("sha256", password.encode(), bytes.fromhex(sale), 200_000).hex()


def salva_password(password):
    if len(password) < 6:
        raise HTTPException(400, "La password deve avere almeno 6 caratteri")
    sale = secrets.token_hex(16)
    # nuovo segreto: chi era collegato con la vecchia password deve rientrare
    scrivi_riservato(FILE_ACCESSO, {"sale": sale, "impronta": impronta(password, sale),
                                    "segreto": secrets.token_hex(32)})


def firma(scadenza, segreto):
    return hmac.new(bytes.fromhex(segreto), str(scadenza).encode(), "sha256").hexdigest()


def collegato(biscotto):
    segreto = leggi_json(FILE_ACCESSO, {}).get("segreto")
    scadenza, _, mac = (biscotto or "").partition(".")
    return bool(segreto and scadenza.isdecimal() and int(scadenza) > time.time()
                and hmac.compare_digest(mac.encode(), firma(int(scadenza), segreto).encode()))


DURATA_APP = 365 * 24 * 3600            # l'app Android chiede la password una volta; si rinnova a ogni apertura


def da_app(richiesta):
    """La richiesta arriva dall'app Android, che si presenta con il suo nome."""
    return richiesta is not None and "RaptorApp/" in richiesta.headers.get("user-agent", "")


def con_biscotto(risposta, richiesta=None):
    breve = di_schermo(richiesta)          # sul monitor l'accesso vale un'ora e non resta salvato
    durata = DURATA_APP if da_app(richiesta) else DURATA_ACCESSO
    scadenza = int(time.time()) + (3600 if breve else durata)
    valore = f"{scadenza}.{firma(scadenza, leggi_json(FILE_ACCESSO, {})['segreto'])}"
    risposta.set_cookie("casa", valore, max_age=None if breve else durata, httponly=True, samesite="strict")
    return risposta


def verifica_password(password):
    """Controlla la password; dopo 5 errori fa aspettare un minuto."""
    if time.time() < errori_accesso["blocco_fino"]:
        raise HTTPException(429, "Troppi tentativi: aspetta un minuto")
    dati = leggi_json(FILE_ACCESSO, {})
    if dati and hmac.compare_digest(impronta(password, dati["sale"]), dati["impronta"]):
        errori_accesso["volte"] = 0
        return
    errori_accesso["volte"] += 1
    if errori_accesso["volte"] >= 5:
        errori_accesso.update(volte=0, blocco_fino=time.time() + 60)
    raise HTTPException(403, "Password errata")


VOCI_REGISTRO = {
    "/api/termostato/casa": ("termostato", "Orari di Casa modificati"),
    "/api/termostato/generale": ("termostato", "Impostazioni del termostato salvate"),
    "/api/termostato/zona": ("termostato", "Stanza salvata o dispositivi associati"),
    "/api/termostato/copia": ("termostato", "Orari copiati su altre stanze"),
    "/api/shelly/aggiungi": ("impostazioni", "Shelly aggiunto"), "/api/shelly/collega": ("impostazioni", "Configurazione di uno Shelly nuovo"),
    "/api/genere": ("impostazioni", "Luci, prese, fancoil o valvole modificate"),
    "/api/aspetto": ("impostazioni", "Aspetto modificato"), "/api/menu": ("impostazioni", "Voci del menu modificate"), "/api/apertura": ("impostazioni", "Icona di un sensore cambiata"),
    "/api/screensaver": ("impostazioni", "Screensaver modificato"),
    "/api/schermo/tema": ("impostazioni", "Tema del monitor cambiato"),
    "/api/schermo/colonne": ("impostazioni", "Stanze per riga sul monitor cambiate"),
    "/api/audio": ("impostazioni", "Suoni dei tasti cambiati"),
    "/api/nome": ("impostazioni", "Nome del pannello cambiato"), "/api/password": ("impostazioni", "Password cambiata"),
    "/api/configura": ("impostazioni", "Credenziali Tuya salvate"), "/api/telegram": ("impostazioni", "Telegram modificato"), "/api/ntfy": ("impostazioni", "Allarme che suona modificato"),
    "/api/email": ("impostazioni", "Email modificata"),
    "/api/luogo": ("impostazioni", "Città per alba e tramonto cambiata"), "/api/backup": ("impostazioni", "Backup creato"), "/api/backup/ripristina": ("impostazioni", "Ripristino da un backup"), "/api/rete": ("impostazioni", "Impostazioni di rete cambiate"), "/api/ora": ("impostazioni", "Data e ora modificate"),
    "/api/vpn": ("impostazioni", "Comando VPN"), "/api/stanze": ("impostazioni", "Stanze modificate"),
    "/api/automazioni": ("automazioni", "Automazioni modificate"), "/api/pairing": ("impostazioni", "Ricerca di nuovi dispositivi"),
    "/api/dispositivo": ("impostazioni", "Dispositivo rinominato o rimosso"), "/api/sistema": ("impostazioni", "Riavvio o spegnimento richiesto"),
}


@app.middleware("http")
async def scrivi_registro(richiesta: Request, avanti):
    risposta = await avanti(richiesta)
    percorso = richiesta.url.path
    if richiesta.method == "POST" and risposta.status_code < 300 and not percorso.endswith(("/trova", "/annulla", "/grafico")):
        for inizio, (tipo, testo) in VOCI_REGISTRO.items():
            if percorso == inizio or percorso.startswith(inizio + "/") and inizio != "/api/termostato/zona":
                annota(tipo, testo)
                break
    return risposta


def controlla_giorno(giorno):
    if giorno == "oggi":
        return giorno_di(time.time())
    if giorno and not re.fullmatch(r"\d{4}-\d{2}-\d{2}", giorno):
        raise HTTPException(400, "giorno non valido")
    return giorno


@app.get("/api/registro")
def api_registro(giorno: str = ""):
    giorno = controlla_giorno(giorno)
    if giorno:
        righe = leggi_giorno(giorno)[::-1][:2000]
    else:
        with registro_blocco:
            righe = registro[::-1][:1000]
    return {"righe": righe, "giorno": giorno, "giorni": giorni_registrati(), "oggi": giorno_di(time.time())}


NOMI_TIPI = {"porte": "Porte e finestre", "movimento": "Movimento", "rele": "Relè e prese", "caldaia": "Caldaia",
             "termostato": "Termostati", "automazioni": "Automazioni", "impostazioni": "Impostazioni",
             "avvisi": "Avvisi", "allarme": "Allarme", "tasti": "Tasti"}


def csv_registro(giorno="", tipo=""):
    """Il registro di un giorno (o di tutti), in un file che si apre con Excel."""
    righe = [r for g in ([giorno] if giorno else giorni_registrati()) for r in leggi_giorno(g)
             if not tipo or r[1] == tipo]
    fuori = io.StringIO()
    scrivi = csv.writer(fuori, delimiter=";", lineterminator="\r\n")
    scrivi.writerow(["Data", "Ora", "Tipo", "Evento"])
    for r in righe:
        q = time.localtime(r[0])
        testo = "'" + r[2] if r[2][:1] in "=+-@" else r[2]       # Excel non deve prenderlo per una formula
        scrivi.writerow([time.strftime("%d/%m/%Y", q), time.strftime("%H:%M:%S", q), NOMI_TIPI.get(r[1], r[1]), testo])
    return "\ufeff" + fuori.getvalue(), len(righe)


def nome_registro(giorno, tipo):
    return f"registro-{tipo + '-' if tipo else ''}{giorno or 'tutto'}.csv"


@app.get("/api/registro/csv")
def api_csv_registro(giorno: str = "", tipo: str = ""):
    giorno = controlla_giorno(giorno)
    if tipo and tipo not in NOMI_TIPI:
        raise HTTPException(400, "tipo non valido")
    return Response(csv_registro(giorno, tipo)[0], media_type="text/csv; charset=utf-8",
                    headers={"Content-Disposition": f'attachment; filename="{nome_registro(giorno, tipo)}"'})


class SceltaRegistro(BaseModel):
    giorno: str
    tipo: str = ""


@app.post("/api/registro/email")
def api_email_registro(s: SceltaRegistro, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    giorno = controlla_giorno(s.giorno)
    if not giorno or s.tipo and s.tipo not in NOMI_TIPI:
        raise HTTPException(400, "scelta non valida")
    testo, quanti = csv_registro(giorno, s.tipo)
    data = "/".join(giorno.split("-")[::-1])
    titolo = f"{nome_pannello()}: registro {'«' + NOMI_TIPI[s.tipo] + '» ' if s.tipo else 'eventi '}del {data}"
    try:
        invia_email(titolo, f"{titolo}.\nEventi: {quanti}. Il file allegato si apre con Excel.",
                    testo, nome_registro(giorno, s.tipo))
    except RuntimeError as e:
        raise HTTPException(502, str(e))
    return {"messaggio": "Email inviata: controlla la posta."}


@app.post("/api/registro/svuota")
def api_svuota_registro(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with registro_blocco:
        registro.clear()
        da_archiviare.clear()
        for f in EVENTI.glob("*.jsonl"):
            f.unlink(missing_ok=True)
    annota("impostazioni", "Registro cancellato")
    salva_registro()
    return {"ok": True}


def da_dentro(richiesta):
    """Vero solo per chi chiama dalla Raspberry stessa e senza passaggi in mezzo (proxy, tunnel)."""
    ospite = (richiesta.headers.get("host") or "").rsplit(":", 1)[0]
    return bool(richiesta.client) and richiesta.client.host in ("127.0.0.1", "::1") and ospite in ("127.0.0.1", "localhost") \
        and not any(h in richiesta.headers for h in ("x-forwarded-for", "forwarded"))


SCHERMO_LEGGE = ("/schermo", "/api/schermo", "/api/stato", "/api/allarme", "/api/energia")
SCHERMO_COMANDA = re.compile(r"/api/allarme/(inserisci|disinserisci|escludi)|/api/termostato/(generale|casa|copia|zona/[^/]+(/orari)?)|/api/schermo/(grafico|tocco)|/api/comando|/api/dispositivi/[^/]+/impostazioni")


def permesso_allo_schermo(metodo, percorso):
    """Il monitor non ha password: puo solo guardare queste pagine, usare allarme e termostato e accendere luci e prese."""
    if metodo == "GET":
        return percorso in SCHERMO_LEGGE or percorso.startswith("/api/foto/")
    return metodo == "POST" and bool(SCHERMO_COMANDA.fullmatch(percorso))


def dallo_schermo(richiesta):
    return richiesta is not None and getattr(richiesta.state, "schermo", False)


def comandabile_dal_monitor(ident):
    """Senza password, dal monitor si toccano solo le luci e le prese, e solo se il monitor ne mostra la scheda."""
    scheda = {"luce": "luci", "presa": "prese"}.get(leggi_json(FILE_GENERI, {}).get(ident))
    if scheda not in conf_schermo()["sezioni"]:
        raise HTTPException(403, "Si comanda da telefono o computer")


@app.middleware("http")
async def solo_collegati(richiesta: Request, avanti):
    percorso = richiesta.url.path
    dentro = collegato(richiesta.cookies.get("casa"))
    richiesta.state.schermo = not dentro and da_dentro(richiesta) and permesso_allo_schermo(richiesta.method, percorso)
    if percorso != "/accesso" and not dentro and not richiesta.state.schermo:
        if percorso.startswith("/api/"):
            return JSONResponse({"detail": "accesso richiesto"}, status_code=401)
        return RedirectResponse("/accesso", status_code=303)
    risposta = await avanti(richiesta)
    risposta.headers["X-Frame-Options"] = "DENY"
    risposta.headers["Cache-Control"] = "no-store"
    return risposta


class Entrata(BaseModel):
    password: str


class Cambio(BaseModel):
    vecchia: str
    nuova: str


def orario(quando=None):
    """L'ora con i secondi, a 24 o a 12 ore secondo la scelta in Data e ora."""
    formato = "%I:%M:%S %p" if aspetto()["ore"] == "12" else "%H:%M:%S"
    return time.strftime(formato, time.localtime(quando))


def nome_pannello():
    return leggi_json(FILE_PANNELLO, {}).get("nome") or NOME_PREDEFINITO


def aspetto():
    salvato = leggi_json(FILE_ASPETTO, {})
    return {voce: salvato.get(voce) if salvato.get(voce) in validi else validi[0]
            for voce, validi in SCELTE_ASPETTO.items()}


# "aspetto" non si puo nascondere: e li che si riaccendono le altre voci
VOCI_NASCONDIBILI = ("casa", "sensori", "luci", "prese", "fancoil", "valvole", "energia", "scenari", "automazioni", "termostato", "allarme",
                     "gateway", "z2m", "impostazioni", "rete", "vpn", "dataora", "notifiche", "schermo", "audio", "sistema", "registro",
                     "manutenzione")


def voci_nascoste():
    salvate = leggi_json(FILE_MENU, {}).get("nascoste", [])
    return [v for v in VOCI_NASCONDIBILI if v in salvate]


def ordine_menu():
    salvato = leggi_json(FILE_MENU, {}).get("ordine", [])
    return [v for v in salvato if v == "aspetto" or v in VOCI_NASCONDIBILI]


def vesti(testo):
    """Inserisce versione e nome nella pagina; l'ultima parola del nome va in giallo."""
    nome = nome_pannello()
    prima, _, ultima = nome.rpartition(" ")
    logo = f'{html.escape(prima)} <span class="giallo">{html.escape(ultima)}</span>'
    attributi = " ".join(f'data-{voce}="{valore}"' for voce, valore in aspetto().items())
    if FILE_ASPETTO.exists():
        attributi += " data-salvato"
    attributi += f' data-nascoste="{" ".join(voci_nascoste())}" data-ordine="{" ".join(ordine_menu())}" data-tema-monitor="{tema_monitor()}" data-colonne-monitor="{colonne_monitor()}"'
    testo = testo.replace('<html lang="it">', f'<html lang="it" {attributi}>')
    return (testo.replace("__VERSIONE__", VERSIONE).replace("__LOGO__", logo)
            .replace("__NOME__", html.escape(nome)))


class Pannello(BaseModel):
    nome: str


class Gusto(BaseModel):
    voce: str
    valore: str


class VociMenu(BaseModel):
    nascoste: list[str] | None = None      # None = lascia com'e
    ordine: list[str] | None = None


@app.post("/api/menu")
def api_menu(m: VociMenu, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if any(v not in VOCI_NASCONDIBILI for v in m.nascoste or []) or \
            any(v != "aspetto" and v not in VOCI_NASCONDIBILI for v in m.ordine or []):
        raise HTTPException(400, "voce non valida")
    with blocco:
        salvato = leggi_json(FILE_MENU, {})
        for chiave, valore in (("nascoste", m.nascoste), ("ordine", m.ordine)):
            if valore is not None:
                salvato[chiave] = list(dict.fromkeys(valore))
        FILE_MENU.write_text(json.dumps(salvato), encoding="utf-8")
    return {"ok": True}


@app.post("/api/aspetto")
def api_aspetto(g: Gusto, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if g.valore not in SCELTE_ASPETTO.get(g.voce, ()):
        raise HTTPException(400, "scelta non valida")
    with blocco:
        dati = dict(aspetto(), **{g.voce: g.valore})
        FILE_ASPETTO.write_text(json.dumps(dati, indent=2), encoding="utf-8")
    return {"ok": True}


class Apertura(BaseModel):
    id: str
    tipo: str


class Genere(BaseModel):
    ids: list[str]
    genere: str = ""


@app.post("/api/genere")
def api_genere(g: Genere, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if g.genere not in ("", "luce", "presa", "fancoil", "valvola") or any(i not in dispositivi for i in g.ids):
        raise HTTPException(400, "scelta non valida")
    with blocco:
        scelti = leggi_json(FILE_GENERI, {})
        for i in g.ids:
            if g.genere:
                scelti[i] = g.genere
            else:
                scelti.pop(i, None)
        FILE_GENERI.write_text(json.dumps(scelti), encoding="utf-8")
    return {"ok": True}


@app.post("/api/apertura")
def api_apertura(a: Apertura, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if a.tipo not in TIPI_APERTURA or a.id not in dispositivi:
        raise HTTPException(400, "scelta non valida")
    with blocco:
        dati = leggi_json(FILE_APERTURE, {})
        dati[a.id] = a.tipo
        FILE_APERTURE.write_text(json.dumps(dati, indent=2), encoding="utf-8")
    return {"ok": True}


@app.post("/api/nome")
def api_nome(n: Pannello, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    nome = " ".join(n.nome.split())
    if len(nome) > 20:
        raise HTTPException(400, "Il nome può avere al massimo 20 caratteri")
    FILE_PANNELLO.write_text(json.dumps({"nome": nome}), encoding="utf-8")
    return {"nome": nome_pannello()}


@app.get("/accesso", response_class=HTMLResponse)
def pagina_accesso(richiesta: Request = None):
    nuova = not leggi_json(FILE_ACCESSO, {})
    return sul_monitor(vesti(ACCESSO.replace("__NUOVA__", "true" if nuova else "false")), richiesta)


@app.post("/accesso")
def api_entra(e: Entrata, x_casa: str = Header(default=""), richiesta: Request = None):
    controlla_origine(x_casa)
    if leggi_json(FILE_ACCESSO, {}):
        verifica_password(e.password)
    else:
        salva_password(e.password)   # primo avvio: questa diventa la password
    return con_biscotto(JSONResponse({"ok": True}), richiesta)


@app.post("/api/password")
def api_password(c: Cambio, x_casa: str = Header(default=""), richiesta: Request = None):
    controlla_origine(x_casa)
    verifica_password(c.vecchia)
    salva_password(c.nuova)
    return con_biscotto(JSONResponse({"messaggio": "Password cambiata."}), richiesta)


@app.post("/api/esci")
def api_esci(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    risposta = JSONResponse({"ok": True})
    risposta.delete_cookie("casa")
    return risposta


# ---------------------------------------------------------------- configurazione guidata

class Credenziali(BaseModel):
    access_id: str
    secret: str
    regione: str = "eu"


def spiega_errore(testo):
    t = testo.lower()
    if "clientid" in t or "client_id" in t:
        return "Access ID non riconosciuto: ricopialo, e controlla il data center."
    if "sign" in t:
        return "Access Secret errato: ricopialo per intero."
    if "expire" in t or "subscri" in t:
        return "Il servizio IoT Core è scaduto o non attivo: rinnovalo su iot.tuya.com."
    if "permission" in t or "deny" in t:
        return "Permesso negato: controlla le API autorizzate (passo 2) e il data center."
    return testo


@app.get("/api/configura")
def api_configurazione():
    dati = leggi_json(FILE_CLOUD, {})
    chiave = dati.get("apiKey") or ""   # il Secret non esce mai dalla Raspberry
    return {"configurato": bool(chiave), "access_id": "…" + chiave[-4:] if chiave else "",
            "regione": dati.get("apiRegion") or "eu"}


@app.post("/api/configura")
def api_configura(c: Credenziali, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    chiave, segreto = c.access_id.strip(), c.secret.strip()
    if not chiave or not segreto or c.regione not in REGIONI:
        raise HTTPException(400, "Inserisci Access ID e Access Secret")
    with blocco:
        if scansione["in_corso"] or pairing["in_corso"]:
            raise HTTPException(409, "C'è un'operazione in corso: riprova tra poco")
        scansione.update(in_corso=True, tipo="", messaggio="Collegamento a Tuya...")
    try:
        cloud = tinytuya.Cloud(apiRegion=c.regione, apiKey=chiave, apiSecret=segreto)
        if cloud.error:
            raise RuntimeError(cloud.error.get("Payload", "accesso al cloud fallito"))
        primo = cloud.getdevices(False)   # senza ID: tutti gli account collegati al progetto
        if isinstance(primo, dict):
            raise RuntimeError(primo.get("Payload") or primo.get("Error") or "risposta non valida")
        if not primo:
            raise RuntimeError("nessun dispositivo: collega l'app Tuya al progetto (passo 3)")
        diretto = next((d["id"] for d in primo if not d.get("sub")), primo[0]["id"])
        cloud.apiDeviceID = diretto
        elenco, _ = scarica_elenco(cloud, tieni_mancanti=False)
        salva_elenco(elenco)
        scrivi_riservato(FILE_CLOUD, {"apiKey": chiave, "apiSecret": segreto,
                                      "apiRegion": c.regione, "apiDeviceID": diretto})
    except Exception as e:
        scansione.update(in_corso=False, messaggio="")
        raise HTTPException(502, spiega_errore(str(e)))
    scenari_tuya.clear()
    scansione.update(in_corso=False)
    avvia_scansione()
    return {"messaggio": f"Collegato: {len(elenco)} dispositivi scaricati. "
                         "Ora cerco i loro indirizzi nella rete (circa 20 secondi)."}


class Valvola(BaseModel):
    id: str
    aperta: bool
    dp: str = ""


class Comando(BaseModel):
    id: str
    dp: str
    acceso: bool


def controlla_origine(x_casa):
    # impedisce che altri siti aperti nel browser mandino comandi alla Raspberry
    if x_casa != "1":
        raise HTTPException(403, "richiesta non valida")


# ---------------------------------------------------------------- stanze

# categorie Tuya dei sensori: temperatura, porta, movimento, presenza, fumo, acqua, gas, luce, CO2, vibrazione
CATEGORIE_SENSORE = {"wsdcg", "mcs", "pir", "hps", "ywbj", "sj", "rqbj", "ldcg", "co2bj", "zd"}


def solo_sensore(d, rete):
    """Un dispositivo che misura o rileva soltanto: finisce nella pagina Sensori."""
    codici = {str(i.get("code") or "") for i in (d.get("mapping") or {}).values()}
    if d.get("category") in CATEGORIE_SENSORE:
        return True
    if dp_testina(d) or any(c.startswith("switch") for c in codici):
        return False
    return e_sensore(d, rete) or bool(codici & {"button_action", *CODICI_TEMPERATURA, *CODICI_UMIDITA, *STATI_TESTO, "doorcontact_state"})


def leggi_stanze():
    dati = leggi_json(FILE_STANZE, {})
    return {"stanze": dati.get("stanze", []), "ordine_sensori": dati.get("ordine_sensori", []),
            "importate": "stanze" in dati}


def salva_stanze(dati):
    FILE_STANZE.write_text(json.dumps({"stanze": dati["stanze"], "ordine_sensori": dati["ordine_sensori"]}, indent=2),
                           encoding="utf-8")


def chiedi_tuya(url, azione="GET", corpo=None):
    r = apri_cloud().cloudrequest(url, action=azione, post=corpo)
    controlla_risposta(r)
    return r.get("result")


def importa_stanze():
    """Legge le stanze dell'app Tuya, mantenendo l'ordine scelto nel pannello."""
    dati = leggi_stanze()
    vecchie = {(s.get("casa"), s.get("tuya")): (n, s) for n, s in enumerate(dati["stanze"])}
    nuove = []
    for casa in leggi_case():
        info = chiedi_tuya(f"/v1.0/homes/{casa['id']}/rooms") or {}
        for r in info.get("rooms") or []:
            rid = str(r["room_id"])
            elenco = chiedi_tuya(f"/v1.0/homes/{casa['id']}/rooms/{rid}/devices") or []
            if isinstance(elenco, dict):
                elenco = elenco.get("devices") or []
            n, prima = vecchie.get((casa["id"], rid), (len(dati["stanze"]) + len(nuove), {}))
            nuove.append((n, {"id": prima.get("id") or uuid.uuid4().hex, "nome": r.get("name", "Stanza"),
                              "tuya": rid, "casa": casa["id"],
                              "dispositivi": [str(x.get("id") or x.get("device_id")) for x in elenco]
                              + [i for i in prima.get("dispositivi", []) if i.startswith("z2m-")]}))
    dati["stanze"] = [s for _, s in sorted(nuove, key=lambda x: x[0])]
    salva_stanze(dati)


class NomeStanza(BaseModel):
    id: str = ""
    nome: str


class IdStanza(BaseModel):
    id: str


class Spostamento(BaseModel):
    dispositivo: str
    stanza: str = ""          # "" = nessuna stanza


class OrdineStanze(BaseModel):
    stanze: list[str]
    sensori: list[str]


def modifica_stanze(azione):
    """Esegue una modifica: prima sull'app Tuya (se collegata), poi nel pannello."""
    with blocco_stanze:
        dati = leggi_stanze()
        try:
            azione(dati, FILE_CLOUD.exists())
        except HTTPException:
            raise
        except Exception as e:
            raise HTTPException(502, f"Tuya non ha accettato la modifica: {e}")
        salva_stanze(dati)
    return {"ok": True}


def trova_stanza(dati, ident):
    s = next((s for s in dati["stanze"] if s["id"] == ident), None)
    if not s:
        raise HTTPException(404, "questa stanza non esiste più")
    return s


@app.post("/api/stanze/importa")
def api_importa_stanze(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    try:
        with blocco_stanze:
            importa_stanze()
    except Exception as e:
        raise HTTPException(502, f"Non riesco a leggere le stanze dall'app: {e}")
    return {"ok": True}


@app.post("/api/stanze")
def api_salva_stanza(n: NomeStanza, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    nome = n.nome.strip()[:25]
    if not nome:
        raise HTTPException(400, "scrivi il nome della stanza")

    def azione(dati, collegato):
        if n.id:
            s = trova_stanza(dati, n.id)
            if collegato and s["tuya"]:
                chiedi_tuya(f"/v1.0/homes/{s['casa']}/rooms/{s['tuya']}", "PUT", {"name": nome})
            s["nome"] = nome
        else:
            casa = rid = ""
            if collegato:
                casa = leggi_case()[0]["id"]
                rid = str(chiedi_tuya(f"/v1.0/homes/{casa}/room", "POST", {"name": nome}))
            dati["stanze"].append({"id": uuid.uuid4().hex, "nome": nome, "tuya": rid, "casa": casa, "dispositivi": []})
    return modifica_stanze(azione)


@app.post("/api/stanze/elimina")
def api_elimina_stanza(scelta: IdStanza, x_casa: str = Header(default="")):
    controlla_origine(x_casa)

    def azione(dati, collegato):
        s = trova_stanza(dati, scelta.id)
        if collegato and s["tuya"]:
            chiedi_tuya(f"/v1.0/homes/{s['casa']}/rooms/{s['tuya']}", "DELETE")
        dati["stanze"].remove(s)
    return modifica_stanze(azione)


@app.post("/api/stanze/sposta")
def api_sposta_in_stanza(m: Spostamento, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if m.dispositivo not in dispositivi:
        raise HTTPException(404, "dispositivo sconosciuto")

    def azione(dati, collegato):
        nuova = trova_stanza(dati, m.stanza) if m.stanza else None
        vecchia = next((s for s in dati["stanze"] if m.dispositivo in s["dispositivi"]), None)
        if nuova is vecchia:
            return
        corpo = {"device_ids": [m.dispositivo]}

        def tuya(s, verbo):
            if collegato and s and s["tuya"] and not m.dispositivo.startswith("z2m-"):
                chiedi_tuya(f"/v1.0/homes/{s['casa']}/rooms/{s['tuya']}/devices", verbo, corpo)
        tuya(vecchia, "DELETE")
        try:
            tuya(nuova, "POST")
        except Exception:
            tuya(vecchia, "POST")           # torna dov'era
            raise
        if vecchia:
            vecchia["dispositivi"].remove(m.dispositivo)
        if nuova:
            nuova["dispositivi"].append(m.dispositivo)
    return modifica_stanze(azione)


@app.post("/api/stanze/ordine")
def api_ordine_stanze(o: OrdineStanze, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with blocco_stanze:       # l'ordine resta solo nel pannello
        dati = leggi_stanze()
        posto = {i: n for n, i in enumerate(o.stanze)}
        dati["stanze"].sort(key=lambda s: posto.get(s["id"], len(posto)))
        dati["ordine_sensori"] = list(dict.fromkeys(i for i in o.sensori if i in dispositivi))
        salva_stanze(dati)
    return {"ok": True}


internet = {"ok": None, "quando": 0, "in_corso": False}


def prova_internet():
    try:
        socket.create_connection(("1.1.1.1", 443), timeout=3).close()
        internet["ok"] = True
    except OSError:
        internet["ok"] = False
    internet["in_corso"] = False


def salute():
    """Le spie in alto: rete di casa, Zigbee e internet."""
    if not internet["in_corso"] and time.time() - internet["quando"] > 30:
        internet.update(quando=time.time(), in_corso=True)
        threading.Thread(target=prova_internet, daemon=True).start()
    ip, tipo = "", "LAN"
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect(("192.0.2.1", 9))         # non parte nulla: serve solo a sapere il nostro indirizzo
            ip = s.getsockname()[0]
        for riga in Path("/proc/net/route").read_text().splitlines()[1:]:
            pezzi = riga.split()
            if pezzi[1] == "00000000":
                tipo = "Wi-Fi" if pezzi[0].startswith("wl") else "LAN"
                break
    except (OSError, IndexError):
        pass
    return {"ip": "" if ip.startswith("127.") else ip, "tipo": tipo, "internet": internet["ok"],
            "zigbee": ponte.online if righe_z2m() else None}


class ShellyScelto(BaseModel):
    mac: str = ""
    ssid: str = ""
    rete: str = ""
    password: str = ""


@app.get("/api/shelly")
def api_shelly():
    return shelly_stato


@app.post("/api/shelly/cerca")
def api_cerca_shelly(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    lavoro_shelly(cerca_shelly)
    return {"ok": True}


@app.post("/api/shelly/aggiungi")
def api_aggiungi_shelly(s: ShellyScelto, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    x = next((x for x in shelly_stato["trovati"] if x["mac"] == s.mac), None)
    if not x:
        raise HTTPException(404, "Ripeti la ricerca")
    try:
        nome = aggiungi_shelly(x)
    except (ValueError, OSError) as e:
        raise HTTPException(502, str(e))
    x["aggiunto"] = True
    return {"ok": True, "nome": nome}


@app.post("/api/shelly/collega")
def api_collega_shelly(s: ShellyScelto, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if s.ssid not in shelly_stato["nuovi"]:
        raise HTTPException(404, "Ripeti la ricerca")
    if not 1 <= len(s.rete.encode()) <= 32 or len(s.password) > 63 or (s.password and len(s.password) < 8):
        raise HTTPException(400, "Controlla nome e password del Wi-Fi (password di almeno 8 caratteri)")
    lavoro_shelly(configura_shelly, s.ssid, s.rete, s.password)
    return {"ok": True}


@app.get("/api/stato")
def api_stato():
    with allarme_blocco:
        sirena = leggi_allarme()["sirena"]
    with blocco:
        genitori = {d.get("parent") for d in dispositivi.values() if d.get("parent")}
        rete = leggi_json(FILE_IP, {})
        elenco = [scheda(d, genitori, rete) for d in dispositivi.values()]
        caldaia = {(r["id"], str(r["dp"])) for r in termostato["caldaia"]}
        for x in elenco:          # il rele che accende la caldaia si riconosce e chiede conferma
            for i in x["interruttori"]:
                i["caldaia"] = (x["id"], str(i["dp"])) in caldaia
                i["sirena"] = sirena == f"{x['id']}:{i['dp']}"
        regole = [dict(r, valore_ora=valore_ora(r), **etichette(r),
                       ultimo_dato=dal_gateway.get(r["sensore"], "")) for r in automazioni]
    posto = {ident: n for n, ident in enumerate(leggi_json(FILE_ORDINE, []))}
    elenco.sort(key=lambda s: (posto.get(s["id"], len(posto)), s["nome"].lower()))
    adesso = time.time()          # ora della Raspberry, nel suo fuso: la pagina la mostra in alto
    return {"ora_locale": adesso + time.localtime(adesso).tm_gmtoff, "dispositivi": elenco, "scansione": dict(scansione), "pairing": dict(pairing),
            "automazioni": regole, "misura": dict(misura), "termostato": stato_termostato(), "stanze": leggi_stanze(),
            "salute": salute(), "sole": sole_del_giorno(), "menu": {"nascoste": voci_nascoste(), "ordine": ordine_menu()}}


@app.post("/api/scansione")
def api_scansione(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    avvia_scansione()
    return {"ok": True}


@app.post("/api/sincronizza")
def api_sincronizza(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with blocco:
        if scansione["in_corso"] or pairing["in_corso"]:
            return {"ok": False}
        scansione.update(in_corso=True, tipo="sync", messaggio="Sincronizzazione con Tuya (circa 30 secondi)...")
    threading.Thread(target=esegui_sincronizzazione, daemon=True).start()
    return {"ok": True}


class Scelta(BaseModel):
    id: str
    via: str = ""       # solo Zigbee2MQTT: "" tutta la rete, "coordinator" o il dispositivo che fa da ripetitore


@app.post("/api/pairing")
def api_pairing(scelta: Scelta, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with blocco:
        genitori = {d.get("parent") for d in dispositivi.values() if d.get("parent")}
        d = dispositivi.get(scelta.id)
        if not d or not e_gateway(d, genitori, leggi_json(FILE_IP, {})):
            raise HTTPException(404, "gateway sconosciuto")
        if pairing["in_corso"]:
            raise HTTPException(409, "pairing gia in corso")
        annulla_pairing.clear()
        solo, chi = "", "Tutta la rete Zigbee"
        if "z2m" in d and scelta.via == "coordinator":
            solo, chi = "coordinator", "Solo la chiavetta"
        elif "z2m" in d and scelta.via:
            tramite = dispositivi.get(scelta.via) or {}
            if not (tramite.get("z2m") or {}).get("ripetitore"):
                raise HTTPException(404, "questo dispositivo non può fare da ripetitore")
            solo, chi = tramite["z2m"]["nome"], f"Solo {tramite.get('name', 'il ripetitore')}"
        pairing.update(in_corso=True, zigbee=True, trovati=[], rifiuto="", messaggio=f"Apro il gateway {d.get('name', '')}...")
    if "z2m" in d:
        threading.Thread(target=pairing_z2m, args=(solo, chi), daemon=True).start()
    else:
        threading.Thread(target=esegui_pairing, args=(d["id"], d.get("name", "")), daemon=True).start()
    return {"ok": True}


def aspetta_wifi():
    """Il dispositivo Wi-Fi si aggiunge dall'app Tuya: qui si aspetta che compaia nell'account."""
    try:
        cloud = apri_cloud()
        fine = time.time() + DURATA_ATTESA_WIFI
        aggiunti = []
        while time.time() < fine and not aggiunti:
            pairing["messaggio"] = (f"Aspetto il nuovo dispositivo ({max(0, int(fine - time.time()))} s): "
                                    "aggiungilo ora dall'app Tuya sul telefono.")
            if annulla_pairing.wait(10):
                break
            elenco, noti = scarica_elenco(cloud)
            aggiunti = [d for d in elenco if d["id"] not in noti]
        if aggiunti:
            salva_elenco(elenco)
            nomi = ", ".join(d.get("name", d["id"]) for d in aggiunti)
            pairing["messaggio"] = f"Aggiunto: {nomi}. Cerco il suo indirizzo nella rete..."
            with blocco:
                libera = not scansione["in_corso"]
                if libera:
                    scansione.update(in_corso=True, tipo="scan", messaggio="Scansione in corso (circa 20 secondi)...")
            if libera:
                esegui_scansione()
            pairing["messaggio"] = f"Aggiunto: {nomi}."
        elif annulla_pairing.is_set():
            pairing["messaggio"] = "Attesa annullata."
        else:
            pairing["messaggio"] = "Nessun nuovo dispositivo trovato. Se lo hai aggiunto, premi Sincronizza."
    except Exception as e:
        pairing["messaggio"] = f"Aggiunta fallita: {e}"
    finally:
        pairing["in_corso"] = False


@app.post("/api/wifi")
def api_wifi(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with blocco:
        if pairing["in_corso"] or scansione["in_corso"]:
            raise HTTPException(409, "C'è un'operazione in corso: riprova tra poco")
        annulla_pairing.clear()
        pairing.update(in_corso=True, zigbee=False, trovati=[], messaggio="Mi collego a Tuya...")
    threading.Thread(target=aspetta_wifi, daemon=True).start()
    return {"ok": True}


@app.post("/api/pairing/annulla")
def api_annulla(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    annulla_pairing.set()
    return {"ok": True}


class Indirizzo(BaseModel):
    id: str
    ip: str


@app.post("/api/ip")
def api_ip(dati: Indirizzo, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    try:
        indirizzo = ipaddress.ip_address(dati.ip.strip())
    except ValueError:
        raise HTTPException(400, "indirizzo IP non valido")
    with blocco:
        d = dispositivi.get(dati.id)
    if not d or not indirizzo.is_private:
        raise HTTPException(400, "serve un dispositivo noto e un IP della rete locale")
    ip = str(indirizzo)
    versione = trova_versione(d, ip)
    if not versione:
        raise HTTPException(400, "il dispositivo non risponde a questo IP: controlla l'indirizzo, "
                                 "premi Sincronizza da Tuya e chiudi l'app sul telefono")
    cache = leggi_json(FILE_IP, {})
    cache[d["id"]] = {"ip": ip, "version": str(versione)}
    FILE_IP.write_text(json.dumps(cache, indent=2), encoding="utf-8")
    avvia_connessioni()
    return {"messaggio": f"Collegato: {ip}, protocollo {versione}"}


def leggi_scenari():
    """Scenari "Tocca per eseguire" di tutte le case dell'account."""
    cloud = apri_cloud()

    def chiedi(url):
        r = cloud.cloudrequest(url)
        controlla_risposta(r)
        return r.get("result") or []

    utente = chiedi(f"/v1.0/devices/{cloud.apiDeviceID.split(',')[0]}")["uid"]
    trovati = []
    for casa_tuya in chiedi(f"/v1.0/users/{utente}/homes"):
        for s in chiedi(f"/v1.1/homes/{casa_tuya['home_id']}/scenes"):
            with blocco:
                comandati = [dispositivi[a["entity_id"]].get("name", "") for a in s.get("actions") or []
                             if a.get("entity_id") in dispositivi]
            trovati.append({"dispositivi": ", ".join(dict.fromkeys(comandati)), "id": str(s["scene_id"]), "casa": str(casa_tuya["home_id"]),
                            "nome": s.get("name", "senza nome"), "nome_casa": casa_tuya.get("name", "")})
    return trovati


def leggi_case():
    """Le case dell'account Tuya: servono per creare uno scenario."""
    cloud = apri_cloud()

    def chiedi(url):
        r = cloud.cloudrequest(url)
        controlla_risposta(r)
        return r.get("result") or []

    utente = chiedi(f"/v1.0/devices/{cloud.apiDeviceID.split(',')[0]}")["uid"]
    return [{"id": str(c["home_id"]), "nome": c.get("name", "Casa")}
            for c in chiedi(f"/v1.0/users/{utente}/homes")]


def comandi_scenario(d, rete):
    """Gli interruttori di un dispositivo usabili in uno scenario (dal suo elenco funzioni)."""
    if e_sensore(d, rete):
        return []
    return [(dp, info["code"]) for dp, info in sorted((d.get("mapping") or {}).items(), key=lambda x: int(x[0]))
            if str(info.get("code", "")).startswith("switch") and str(info.get("type", "Boolean")) == "Boolean"]


class Passo(BaseModel):
    id: str
    dp: str
    acceso: bool
    attesa: int = 0     # secondi da aspettare prima di questo comando


class NuovoScenario(BaseModel):
    nome: str
    casa: str = ""
    passi: list[Passo]


@app.get("/api/scenari-tuya/opzioni")
def api_opzioni_scenario():
    try:
        case = leggi_case()
    except Exception as e:
        raise HTTPException(502, f"Tuya ha risposto: {e}")
    with blocco:
        rete = leggi_json(FILE_IP, {})
        voci = []
        for d in sorted(dispositivi.values(), key=lambda d: d.get("name", "").lower()):
            comandi = [] if "z2m" in d or "shelly" in d else comandi_scenario(d, rete)      # gli scenari Tuya non li vedono
            for dp, codice in comandi:
                parte = f" ({nome_tasto(d['id'], dp, codice)})" if len(comandi) > 1 else ""
                voci.append({"id": d["id"], "dp": dp, "nome": d.get("name", d["id"]) + parte})
    return {"case": case, "comandi": voci}


@app.post("/api/scenari-tuya/crea")
def api_crea_scenario(n: NuovoScenario, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    nome = n.nome.strip()
    if not nome or len(nome) > 40:
        raise HTTPException(400, "Dai un nome allo scenario (massimo 40 caratteri)")
    if not 1 <= len(n.passi) <= 20:
        raise HTTPException(400, "Aggiungi da 1 a 20 comandi")
    azioni = []
    with blocco:
        rete = leggi_json(FILE_IP, {})
        for passo in n.passi:
            d = dispositivi.get(passo.id)
            codice = dict(comandi_scenario(d, rete)).get(passo.dp) if d else None
            if not codice or not 0 <= passo.attesa <= 3600:
                raise HTTPException(400, "Comando non valido")
            if passo.attesa:
                azioni.append({"action_executor": "delay", "executor_property": {
                    "minutes": str(passo.attesa // 60), "seconds": str(passo.attesa % 60)}})
            azioni.append({"action_executor": "dpIssue", "entity_id": passo.id,
                           "executor_property": {codice: passo.acceso}})
    try:
        case = leggi_case()
        casa_tuya = next((c["id"] for c in case if c["id"] == n.casa), case[0]["id"] if case else None)
        if not casa_tuya:
            raise RuntimeError("nessuna casa trovata nell'account")
        r = apri_cloud().cloudrequest(f"/v1.0/homes/{casa_tuya}/scenes", action="POST", post={
            "name": nome, "background": "https://images.tuyacn.com/smart/rule/cover/sport.png",
            "actions": azioni})
        controlla_risposta(r)
    except Exception as e:
        raise HTTPException(502, f"Scenario non creato: {e}")
    return {"messaggio": f"Scenario {nome} creato: lo trovi anche nell'app Tuya."}


@app.get("/api/scenari-tuya")
def api_scenari():
    try:
        trovati = leggi_scenari()
    except Exception as e:
        raise HTTPException(502, f"Tuya ha risposto: {e}")
    with blocco:
        scenari_tuya[:] = trovati
    return {"scenari": trovati}


class Scenario(BaseModel):
    id: str


@app.post("/api/scenari-tuya/avvia")
def api_avvia_scenario(scelta: Scenario, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with blocco:
        s = next((s for s in scenari_tuya if s["id"] == scelta.id), None)
    if not s:
        raise HTTPException(404, "scenario sconosciuto: premi Aggiorna elenco")
    try:
        r = apri_cloud().cloudrequest(f"/v1.0/homes/{s['casa']}/scenes/{s['id']}/trigger", action="POST")
        controlla_risposta(r)
        if r.get("result") is False:
            raise RuntimeError("scenario non eseguito")
    except Exception as e:
        raise HTTPException(502, f"Tuya ha risposto: {e}")
    return {"messaggio": f"Scenario avviato: {s['nome']}"}


@app.post("/api/segnale")
def api_segnale(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    avvia_misura()
    return {"ok": True}


class Azione(BaseModel):
    tipo: str               # "dispositivo", "scenario", "temperatura" oppure "telegram"
    bersaglio: str = ""     # id del dispositivo o dello scenario
    dp_azione: str = ""
    acceso: bool = True
    gradi: float = 0        # "temperatura": quanti gradi, in quali stanze e su quali valvole
    stanze: list[str] = []  # id delle stanze del termostato, oppure "casa"
    valvole: list[str] = [] # id delle testine


class Regola(BaseModel):
    id: str = ""            # pieno = modifica di una regola esistente
    nome: str = ""
    sensore: str            # il dispositivo che fa partire la regola
    dp: str = ""            # quale suo dato (vuoto = apertura porta/finestra)
    condizione: str = "1"   # "1"/"0", ">"/"<" oppure un valore di testo
    soglia: float | None = None
    ritardo: int = 0
    azioni: list[Azione]    # cosa fare, una o piu cose
    avvisa: bool = False    # manda anche un messaggio Telegram
    messaggio: str = ""


class Telegram(BaseModel):
    token: str = ""     # vuoto = tieni quello salvato
    chat: str = ""


def token_telegram(nuovo):
    token = nuovo.strip() or leggi_json(FILE_TELEGRAM, {}).get("token", "")
    if not re.fullmatch(r"\d+:[\w-]{20,}", token):
        raise HTTPException(400, "Incolla il token del bot come te lo ha dato BotFather")
    return token


@app.get("/api/telegram")
def api_telegram():
    conf = leggi_json(FILE_TELEGRAM, {})   # il token non esce mai dalla Raspberry
    return {"configurato": bool(conf.get("token")), "chat": ", ".join(conf.get("chat", []))}


@app.post("/api/telegram")
def api_salva_telegram(t: Telegram, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    token = token_telegram(t.token)
    chat = [c for c in re.split(r"[,;\s]+", t.chat) if c]
    if not chat or not all(re.fullmatch(r"-?\d+|@\w+", c) for c in chat):
        raise HTTPException(400, "Il chat ID è un numero (per più chat separale con una virgola)")
    scrivi_riservato(FILE_TELEGRAM, {"token": token, "chat": chat})
    return {"messaggio": "Dati Telegram salvati. Premi Prova per controllare."}


@app.post("/api/telegram/trova")
def api_trova_chat(t: Telegram, x_casa: str = Header(default="")):
    """Legge chi ha scritto di recente al bot, per non dover cercare il chat ID a mano."""
    controlla_origine(x_casa)
    token = token_telegram(t.token)
    try:
        novita = chiama_telegram(token, "getUpdates")
    except RuntimeError as e:
        raise HTTPException(502, str(e))
    trovate = {}
    for u in novita:
        chat = (u.get("message") or u.get("channel_post") or {}).get("chat")
        if chat:
            trovate[str(chat["id"])] = chat.get("title") or chat.get("first_name") or chat.get("username", "")
    return {"chat": [{"id": i, "nome": n} for i, n in trovate.items()]}


@app.post("/api/telegram/prova")
def api_prova_telegram(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    try:
        invia_telegram(f"Prova da {nome_pannello()}: Telegram funziona.")
    except RuntimeError as e:
        raise HTTPException(502, str(e))
    return {"messaggio": "Messaggio inviato: controlla Telegram."}


@app.post("/api/telegram/rimuovi")
def api_rimuovi_telegram(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    FILE_TELEGRAM.unlink(missing_ok=True)
    return {"messaggio": "Telegram scollegato."}


# ---------------------------------------------------------------- allarme che suona (app ntfy)
def nome_canale():
    """Fa da password: chi lo conosce legge gli avvisi, quindi lungo e a caso."""
    return "casa-" + "".join(secrets.choice("abcdefghjkmnpqrstuvwxyz23456789") for _ in range(16))


class Suoneria(BaseModel):
    attivo: bool
    via: str = ""


def telefoni_recenti(via):
    limite = time.time() - (90 if via == "diretta" else 700)       # con ntfy l'app passa ogni pochi minuti
    return sum(1 for quando in telefoni_in_ascolto.values() if quando > limite)


@app.get("/api/ntfy")
def api_ntfy():
    conf = leggi_json(FILE_NTFY, {})       # il nome si vede solo dopo il login: va scritto nell'app
    via = via_avvisi(conf)
    return {"attivo": bool(conf.get("attivo")), "nome": conf.get("nome", ""), "via": via,
            "telefoni": telefoni_recenti(via)}


def stato_avvisi():
    """Quello che serve all'app per suonare: la strada scelta e, se e diretta, cio che sta suonando."""
    conf = leggi_json(FILE_NTFY, {})
    via = via_avvisi(conf) if conf.get("attivo") else ""
    ora = time.time()
    suonano = [{k: x[k] for k in ("sigla", "titolo", "testo")} for x in conf.get("suonano", [])
               if not (x.get("prova") and ora - x.get("ora", 0) > 120)] if via == "diretta" else []
    return {"versione": avvisi_versione[0], "via": via, "server": NTFY if via == "app" else "",
            "canale": conf.get("nome", "") if via == "app" else "", "suonano": suonano, "pannello": nome_pannello(),
            **scelta_avviso()}


@app.get("/api/app/avvisi")
async def api_app_avvisi(da: int = 0, attesa: int = 0, tel: str = ""):
    """L'app aspetta qui (fino a 55 secondi) che ci sia una novita: l'allarme arriva subito."""
    fine = time.monotonic() + max(0, min(attesa, 55))
    while True:
        if re.fullmatch(r"[a-z0-9]{8,32}", tel):
            if tel not in telefoni_in_ascolto and len(telefoni_in_ascolto) >= 50:
                telefoni_in_ascolto.clear()
            telefoni_in_ascolto[tel] = time.time()
        if da != avvisi_versione[0] or time.monotonic() >= fine:
            return stato_avvisi()
        await asyncio.sleep(0.4)


@app.post("/api/ntfy")
def api_salva_ntfy(n: Suoneria, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if n.via and n.via not in VIE_AVVISI:
        raise HTTPException(400, "Scelta non valida")
    prima = leggi_json(FILE_NTFY, {})
    via = n.via or (prima.get("via") if prima.get("via") in VIE_AVVISI else "ntfy" if prima.get("nome") else "app")
    if not n.attivo or via != via_avvisi(prima):
        ferma_squilli()
    with suoneria_blocco:
        conf = leggi_json(FILE_NTFY, {})
        scrivi_riservato(FILE_NTFY, dict(conf, attivo=n.attivo, via=via, nome=conf.get("nome") or nome_canale()))
    novita_avvisi()
    return api_ntfy()


@app.post("/api/ntfy/nuovo")
def api_nuovo_ntfy(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    ferma_squilli()
    conf = leggi_json(FILE_NTFY, {})
    scrivi_riservato(FILE_NTFY, {"attivo": bool(conf.get("attivo")), "via": via_avvisi(conf), "nome": nome_canale()})
    novita_avvisi()
    return api_ntfy()


@app.post("/api/ntfy/prova")
def api_prova_ntfy(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    titolo, testo = f"Prova da {nome_pannello()}", "Cosi suona l'allarme. Chiudi la notifica per farlo smettere."
    via = via_avvisi(leggi_json(FILE_NTFY, {}))
    if via != "ntfy":
        testo = "Cosi suona l'allarme. Premi Silenzia per farlo smettere."
    sigla = nuovo_squillo(titolo, testo, prova=True)
    if via != "diretta":
        try:
            invia_ntfy(titolo, testo, sigla)
        except RuntimeError as e:
            raise HTTPException(502, str(e))
    return {"messaggio": "Avviso inviato: il telefono deve suonare."}


@app.post("/api/ntfy/ferma")
def api_ferma_ntfy(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    ferma_squilli()
    return {"messaggio": "Comando di stop inviato."}


# ---------------------------------------------------------------- energia ed email
class NomePinza(BaseModel):
    k: str
    nome: str


class Prezzo(BaseModel):
    prezzo: float | None = None
    prezzo_fv: float | None = None


class TipoPinza(BaseModel):
    k: str
    tipo: str


class Periodo(BaseModel):
    periodo: str = "giorno"
    indietro: int = 0


class Posta(BaseModel):
    server: str
    porta: int = 465
    sicurezza: str = "ssl"
    utente: str
    password: str = ""
    a: str
    riepilogo: str = "mai"


@app.get("/api/energia")
def api_energia(periodo: str = "giorno", indietro: int = 0):
    canali, ora = canali_energia(), time.time()
    totali = {p: totali_energia(p) for p in ("giorno", "settimana", "mese", "anno")}
    elenco = []
    for c in canali:
        vivo = adesso_energia.get(c["chiave"]) or {}
        muto_adesso = ora - vivo.get("ora", 0) > 30
        elenco.append({"k": c["k"], "s": c["chiave"][0], "nome": c["nome"], "fv": c["fv"], "watt": None if muto_adesso else vivo.get("watt"),
                       "volt": None if muto_adesso else vivo.get("volt"), "muto": muto_adesso,
                       "totali": {p: round(t.get(c["fonte"], 0), 3) for p, t in totali.items()}})
    prezzo, prezzo_fv = prezzi_energia()
    return {"canali": elenco, "grafico": grafico_energia(periodo, indietro, canali), "prezzo": prezzo, "prezzo_fv": prezzo_fv,
            "shelly": bool(righe_shelly()), "email": bool(leggi_json(FILE_EMAIL, {}).get("server")),
            "recupero": {k: energia_stato[k] for k in ("in_corso", "messaggio", "errore")}}


@app.post("/api/energia/tipo")
def api_tipo_pinza(t: TipoPinza, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    canale = next((c for c in canali_energia() if c["k"] == t.k), None)
    if not canale:
        raise HTTPException(404, "questa pinza non c'è più")
    if t.tipo not in ("consumo", "fv"):
        raise HTTPException(400, "scelta non valida")
    with energia_blocco:
        dati = leggi_json(FILE_ENERGIA, {})
        tipi = dati.setdefault("tipi", {})
        if t.tipo == "fv":
            tipi[t.k] = "fv"
        else:
            tipi.pop(t.k, None)
        FILE_ENERGIA.write_text(json.dumps(dati, indent=2), encoding="utf-8")
    if t.tipo == "fv":          # riprende dallo Shelly anche quello che e passato nell'altro verso
        recupera_storico([canale["chiave"][0]])
    return {"ok": True}


@app.post("/api/energia/nome")
def api_nome_pinza(n: NomePinza, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if n.k not in {c["k"] for c in canali_energia()}:
        raise HTTPException(404, "questa pinza non c'è più")
    with energia_blocco:
        dati = leggi_json(FILE_ENERGIA, {})
        nomi = dati.setdefault("nomi", {})
        nome = " ".join(n.nome.split())[:30]
        if nome:
            nomi[n.k] = nome
        else:
            nomi.pop(n.k, None)
        FILE_ENERGIA.write_text(json.dumps(dati, indent=2), encoding="utf-8")
    return {"ok": True}


@app.post("/api/energia/prezzo")
def api_prezzo(p: Prezzo, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    nuovi = {k: getattr(p, k) for k in p.model_fields_set}
    if any(v is not None and not 0 <= v <= 10 for v in nuovi.values()):
        raise HTTPException(400, "il prezzo al kWh va da 0 a 10 euro")
    with energia_blocco:
        FILE_ENERGIA.write_text(json.dumps(dict(leggi_json(FILE_ENERGIA, {}), **{k: v or None for k, v in nuovi.items()}), indent=2),
                                encoding="utf-8")
    return {"ok": True}


@app.get("/api/energia/csv")
def api_csv(periodo: str = "tutto", indietro: int = 0):
    if periodo not in ("tutto", "giorno", "settimana", "mese", "anno"):
        raise HTTPException(400, "periodo non valido")
    nome = "consumi-tutto.csv" if periodo == "tutto" else f"consumi-{periodo}-{periodo_energia(periodo, indietro)[0]}.csv"
    return Response(csv_consumi(periodo, indietro), media_type="text/csv; charset=utf-8",
                    headers={"Content-Disposition": f'attachment; filename="{nome}"'})


@app.post("/api/energia/recupera")
def api_recupera(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    elenco = {c["chiave"][0] for c in canali_energia()}
    if not elenco:
        raise HTTPException(409, "non vedo ancora nessuna pinza")
    recupera_storico(elenco)
    return {"ok": True}


@app.post("/api/energia/email")
def api_manda_consumi(p: Periodo, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if p.periodo not in ("giorno", "settimana", "mese", "anno"):
        raise HTTPException(400, "periodo non valido")
    try:
        manda_consumi(p.periodo, p.indietro)
    except RuntimeError as e:
        raise HTTPException(502, str(e))
    return {"messaggio": "Email inviata: controlla la posta."}


@app.get("/api/email")
def api_email():
    conf = leggi_json(FILE_EMAIL, {})
    return {"server": conf.get("server", ""), "porta": conf.get("porta", 465), "sicurezza": conf.get("sicurezza", "ssl"),
            "utente": conf.get("utente", ""), "a": conf.get("a", ""), "riepilogo": conf.get("riepilogo", "mai"),
            "password_salvata": bool(conf.get("password"))}


@app.post("/api/email")
def api_salva_email(e: Posta, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    vecchia = leggi_json(FILE_EMAIL, {})
    server, utente = e.server.strip().lower(), e.utente.strip()
    destinatari = [x for x in re.split(r"[,;\s]+", e.a) if x]
    if not re.fullmatch(r"[a-z0-9.-]{3,100}", server) or not 1 <= e.porta <= 65535 or e.sicurezza not in ("ssl", "starttls"):
        raise HTTPException(400, "controlla il server di posta e la porta")
    if not utente or len(utente) > 200 or any(c.isspace() for c in utente):
        raise HTTPException(400, "scrivi il tuo indirizzo email")
    if not destinatari or len(destinatari) > 5 or not all(re.fullmatch(r"[^@<>\"]+@[^@<>\"]+\.[^@<>\"]+", x) for x in destinatari):
        raise HTTPException(400, "controlla l'indirizzo a cui mandare")
    password = e.password
    if password and server == "smtp.gmail.com":
        password = "".join(password.split())        # Google la mostra a gruppi di quattro
    if not password:
        # la password salvata vale solo per lo stesso server e lo stesso nome
        if (vecchia.get("server"), vecchia.get("utente"), vecchia.get("porta")) != (server, utente, e.porta) or not vecchia.get("password"):
            raise HTTPException(400, "scrivi la password")
        password = vecchia["password"]
    if e.riepilogo not in RIEPILOGHI:
        raise HTTPException(400, "scelta non valida")
    conf = {"server": server, "porta": e.porta, "sicurezza": e.sicurezza, "utente": utente, "password": password,
            "a": ", ".join(destinatari), "riepilogo": e.riepilogo}
    if e.riepilogo != "mai":        # il primo arriva alla fine del periodo in corso, non subito
        conf["ultimo"] = (vecchia.get("ultimo") if vecchia.get("riepilogo") == e.riepilogo
                          else f"{e.riepilogo}:{periodo_energia(e.riepilogo, 1)[0]}")
    scrivi_riservato(FILE_EMAIL, conf)
    return {"messaggio": "Email salvata. Premi Prova per controllare."}


@app.post("/api/email/prova")
def api_prova_email(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    try:
        invia_email(f"Prova da {nome_pannello()}", "Se leggi questo messaggio, l'email funziona.")
    except RuntimeError as e:
        raise HTTPException(502, str(e))
    return {"messaggio": "Messaggio inviato: controlla la posta (anche lo spam)."}


@app.post("/api/email/rimuovi")
def api_rimuovi_email(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    FILE_EMAIL.unlink(missing_ok=True)
    return {"messaggio": "Email scollegata."}


# ---------------------------------------------------------------- sistema di allarme
FILE_ALLARME = CARTELLA / "allarme.json"
ICONE_MODO = ("luna", "casa", "zampa")
COLORI_MODO = ("blu", "viola", "turchese")     # l'arancione indica i tempi di ritardo


def nome_modo(a, modo):
    if modo == "totale":
        return "Totale"
    return next((m["nome"] for m in a["parziali"] if m["id"] == modo), modo)
SIRENE_PER_INSERIMENTO = 3
allarme_blocco = threading.RLock()
tentativi_pin = []          # orari dei PIN sbagliati


def leggi_allarme():
    # "modi": chi partecipa a ogni modalita; "parziali": le modalita create dall'utente
    a = {"modi": {"totale": []}, "parziali": None, "esclusi": [], "ordine": [], "uscita": 30, "entrata": 30, "sirena": "", "minuti": 3, "luci": [],
         "orari": [], "pin": "", "sale": "", "stato": {}}
    a.update(leggi_json(FILE_ALLARME, {}))
    if a["parziali"] is None:      # chi aveva gia il modo "In casa" se lo ritrova come "Notte"
        a["parziali"] = [{"id": "casa", "nome": "Notte", "icona": "luna", "colore": "blu"}]
        a["modi"].setdefault("casa", [])
    for m in a["parziali"]:        # chi aveva scelto l'arancione per una modalita passa al turchese
        if m["colore"] == "arancio":
            m["colore"] = "turchese"
    a["stato"] = {"modo": "", "fase": "spento", "fino": 0, "causa": "", "sirene": 0, "da_spegnere": [], "orario": "", "scattati": [], "esclusi_ora": [],
                  **a["stato"]}
    return a


def salva_allarme(a):
    FILE_ALLARME.write_text(json.dumps(a, ensure_ascii=False), encoding="utf-8")


def sensori_allarme():
    """Porte, finestre, sensori di movimento e di vibrazione."""
    elenco = []
    for ident, d in list(dispositivi.items()):
        mappa = d.get("mapping") or {}
        codici = {(i or {}).get("code") for i in mappa.values()}
        tipo = "movimento" if codici & {"pir", "presence_state"} else \
            "vibrazione" if "vibration_state" in codici else \
            "porta" if "doorcontact_state" in codici or valore_contatto(ident) is not None else None
        if tipo:
            dps = stati.get(ident, {}).get("dps", {})
            if tipo == "porta":
                attivo = valore_contatto(ident)        # None = non ancora noto
            elif tipo == "vibrazione":
                attivo = dps.get("128") == "vibration"
            else:
                valori = [dps.get(dp) for dp, i in mappa.items() if (i or {}).get("code") in ("pir", "presence_state")]
                valori = [v for v in valori if v is not None]
                attivo = any(v != "none" for v in valori) if valori else None
            elenco.append({"id": ident, "nome": d.get("name", ident), "tipo": tipo, "attivo": attivo,
                           "apertura": tipo_apertura(d) if tipo == "porta" else "",
                           "aperto": tipo == "porta" and attivo is True})
    return sorted(elenco, key=lambda x: (x["tipo"], x["nome"].lower()))


def uscite_allarme():
    """I rele che possono fare da sirena o da luce: mai quelli del riscaldamento."""
    generi = leggi_json(FILE_GENERI, {})
    vietati = {f"{r['id']}:{r['dp']}" for r in termostato["caldaia"] + [r for z in termostato["zone"] for r in z["rele"]]}
    voci = []
    for ident, d in list(dispositivi.items()):
        prese = [dp for dp, i in (d.get("mapping") or {}).items() if str((i or {}).get("code", "")).startswith("switch")]
        for dp in prese:
            if f"{ident}:{dp}" not in vietati:
                voci.append({"chiave": f"{ident}:{dp}", "nome": d.get("name", ident) + (f" (presa {dp})" if len(prese) > 1 else ""),
                             "genere": generi.get(ident) or ("luce" if e_luce(d) else "")})
    return sorted(voci, key=lambda x: x["nome"].lower())


def comanda_uscita(chiave, acceso):
    ident, dp = chiave.rsplit(":", 1)
    w = di_connessione.get(ident)
    if w:
        w.comandi.put((ident, dp, acceso))


def accesa(chiave):
    ident, dp = chiave.rsplit(":", 1)
    return stati.get(ident, {}).get("dps", {}).get(dp)


# messaggi del sistema di allarme: chiave -> (nome, spiegazione, attivo se non si sceglie)
AVVISI_ALLARME = {
    "scattato": ("Allarme scattato", "La sirena suona: quale porta o sensore l'ha fatta partire", True),
    "entrata": ("Qualcuno sta entrando", "Parte il tempo di ingresso, prima che suoni la sirena", False),
    "altri": ("Altri rilevamenti", "Altre porte o movimenti dopo il primo (al massimo uno al minuto)", False),
    "fine": ("La sirena ha smesso", "Finito il tempo della sirena, l'allarme resta inserito", False),
    "sirena": ("La sirena non risponde", "Il relè non si è acceso quando doveva", True),
    "inserito": ("Allarme inserito", "A mano o da orario", False),
    "disinserito": ("Allarme disinserito", "A mano o da orario", False),
}
ultimo_altro = [0.0]


def scelte_avvisi_allarme():
    salvate = leggi_json(FILE_ALLARMI, {}).get("allarme", {})
    return {k: bool(salvate.get(k, v[2])) for k, v in AVVISI_ALLARME.items()}


def suona_telefono(testo):
    nome = nome_pannello()
    sigla = nuovo_squillo(f"ALLARME {nome}", testo)
    if via_avvisi(leggi_json(FILE_NTFY, {})) == "diretta":
        return

    def manda():
        for _ in range(12):
            if da_fermare(sigla):          # disinserito prima che partisse
                return
            try:
                invia_ntfy(f"ALLARME {nome}", testo, sigla)
                if da_fermare(sigla):      # disinserito mentre partiva: la si toglie subito
                    zittisci_ntfy(leggi_json(FILE_NTFY, {}).get("nome"), sigla)
                return
            except RuntimeError as e:
                print("Allarme che suona non inviato:", e, flush=True)
                time.sleep(10)
    threading.Thread(target=manda, daemon=True).start()


def colore_modo(a, modo):
    """Il colore della modalita, lo stesso dei suoi tasti."""
    if modo == "totale":
        return "rosso"
    return next((m["colore"] for m in a["parziali"] if m["id"] == modo), "blu")


def avvisa_allarme(testo, tipo, riga=None, colore="rosso"):
    """Sempre nel registro; su Telegram solo se scelto. Non fa aspettare la sirena."""
    annota("allarme", riga or testo, colore)
    if tipo == "scattato" and leggi_json(FILE_NTFY, {}).get("attivo"):
        suona_telefono(testo)
    if tipo == "altri":
        if time.time() - ultimo_altro[0] < 60:
            return
        ultimo_altro[0] = time.time()
    if scelte_avvisi_allarme()[tipo] and leggi_json(FILE_TELEGRAM, {}).get("chat"):
        def manda():
            for _ in range(10):
                try:
                    return invia_telegram(f"{nome_pannello()}: {testo}")
                except RuntimeError as e:
                    print("Avviso di allarme non inviato:", e, flush=True)
                    time.sleep(30)
        threading.Thread(target=manda, daemon=True).start()


def allarme_evento(ident, vecchi, contatto_prima, dps):
    """Chiamata a ogni novita di un dispositivo: conta solo il passaggio ad aperto o a movimento."""
    aperta = contatto_prima is False and valore_contatto(ident) is True
    if contatto_prima is True and valore_contatto(ident) is False:      # richiusa dopo aver fatto scattare
        with allarme_blocco:
            s = leggi_allarme()["stato"]
            if s["modo"] and any(x["id"] == ident for x in s["scattati"]):
                annota("allarme", f"Ripristino: {dispositivi.get(ident, {}).get('name', ident)} richiusa", "grigio")
    codici = (dispositivi.get(ident) or {}).get("mapping") or {}
    mosso = any((codici.get(dp) or {}).get("code") in ("pir", "presence_state") and v != "none" and vecchi.get(dp) in (None, "none")
                for dp, v in dps.items())
    scosso = any((codici.get(dp) or {}).get("code") == "vibration_state" and v == "vibration" and vecchi.get(dp) in (None, "none")
                 for dp, v in dps.items())
    if not (aperta or mosso or scosso):
        return
    with allarme_blocco:
        a = leggi_allarme()
        s = a["stato"]
        if not s["modo"] or ident not in a["modi"].get(s["modo"], []) or ident in (*a["esclusi"], *s["esclusi_ora"]):
            return
        nome = dispositivi.get(ident, {}).get("name", ident)
        genere = "porta" if aperta else "movimento" if mosso else "vibrazione"
        causa = f"{'aperta' if aperta else genere}: {nome}"
        # la memoria per le schede nella pagina: ogni sensore una volta, con l'ora del primo rilevamento
        if s["fase"] != "uscita" and all(x["id"] != ident for x in s["scattati"]):
            s["scattati"].append({"id": ident, "nome": nome, "tipo": genere,
                                  "ora": time.strftime("%H:%M:%S")})
            salva_allarme(a)
        if s["fase"] == "inserito" and s["sirene"] < SIRENE_PER_INSERIMENTO:
            s.update(fase="entrata", fino=time.time() + a["entrata"], causa=causa)
            salva_allarme(a)
            if a["entrata"]:
                avvisa_allarme(f"Allarme, {causa}: {a['entrata']} secondi per disinserire", "entrata",
                               f"Tempo di ingresso ({a['entrata']} s), {causa} · modalità {nome_modo(a, s['modo'])}", "arancio")
        elif s["fase"] != "uscita":
            avvisa_allarme(f"Allarme, altro rilevamento ({causa})", "altri", f"Rilevato, {causa}", "arancio")


def suona(a):
    s = a["stato"]
    s.update(fase="allarme", fino=time.time() + a["minuti"] * 60, sirene=s["sirene"] + 1, iniziato=time.time(), controllata=False)
    for chiave in [a["sirena"], *a["luci"]]:
        if chiave and (chiave == a["sirena"] or accesa(chiave) is not True):
            comanda_uscita(chiave, True)
            if chiave not in s["da_spegnere"]:
                s["da_spegnere"].append(chiave)
    avvisa_allarme(f"🚨 ALLARME! {s['causa']}", "scattato",
                   f"🚨 ALLARME! {s['causa']} · modalità {nome_modo(a, s['modo'])}")
    if a["sirena"]:
        chi = next((u["nome"] for u in uscite_allarme() if u["chiave"] == a["sirena"]), "relè")
        annota("allarme", f"Sirena attivata: {chi}", "rosso")


def libera_uscita(ident):
    """Chi comanda un dispositivo (dal pannello o con un'automazione) lo toglie dalle mani dell'allarme."""
    with allarme_blocco:
        a = leggi_allarme()
        s = a["stato"]
        resta = [c for c in s["da_spegnere"]
                 if c.rsplit(":", 1)[0] != ident or (c == a["sirena"] and s["fase"] == "allarme")]
        if resta != s["da_spegnere"]:
            s["da_spegnere"] = resta
            salva_allarme(a)


def spegni_uscite(a, chiavi):
    for chiave in chiavi:
        comanda_uscita(chiave, False)


def inserisci(a, modo, esclusi_ora=(), chi="dal pannello"):
    s = a["stato"]
    s.update(modo=modo, fase="uscita", fino=time.time() + a["uscita"], causa="", sirene=0, scattati=[], esclusi_ora=list(esclusi_ora))
    nome, colore = nome_modo(a, modo), colore_modo(a, modo)
    avvisa_allarme(f"Allarme inserito ({nome})", "inserito",
                   f"Inserimento {chi} · modalità {nome}" + (f", {a['uscita']} s per uscire" if a["uscita"] else ""), colore)
    fuori = [x for x in dict.fromkeys([*a["esclusi"], *esclusi_ora]) if x in a["modi"].get(modo, [])]
    if fuori:
        annota("allarme", "Sensori esclusi: " + ", ".join(dispositivi.get(x, {}).get("name", x) for x in fuori), "grigio")


def disinserisci(a, chi="dal pannello"):
    s = a["stato"]
    if not s["modo"]:
        return
    nome = nome_modo(a, s["modo"])
    quando = {"uscita": " durante il tempo di uscita", "entrata": " durante il tempo di ingresso",
              "allarme": " durante l'allarme"}.get(s["fase"], "")
    spegni_uscite(a, s["da_spegnere"])
    ferma_squilli()
    s.update(modo="", fase="spento", causa="", esclusi_ora=[], fino=time.time() + 60)     # per un minuto si ricontrolla che sia spento
    avvisa_allarme("Allarme disinserito", "disinserito", f"Allarme disinserito {chi}{quando} · modalità {nome}", "verde")


def giro_allarme():
    with allarme_blocco:
        a = leggi_allarme()
        s, ora, prima = a["stato"], time.time(), json.dumps(a["stato"])
        adesso = time.localtime(ora)
        minuto = time.strftime("%Y-%m-%d %H:%M", adesso)
        if s["orario"] != minuto:
            s["orario"] = minuto
            for o in a["orari"]:
                if o["ora"] == minuto[-5:] and adesso.tm_wday in o["giorni"]:
                    if o["modo"] == "spento":
                        disinserisci(a, "da orario")
                    elif s["modo"] != o["modo"] and a["modi"].get(o["modo"]):
                        inserisci(a, o["modo"], chi="da orario")
        if s["fase"] == "uscita" and ora >= s["fino"]:
            s["fase"] = "inserito"
            annota("allarme", f"Allarme inserito · modalità {nome_modo(a, s['modo'])}", colore_modo(a, s["modo"]))
        elif s["fase"] == "entrata" and ora >= s["fino"]:
            suona(a)
        elif s["fase"] == "allarme":
            if not s.get("controllata") and ora - s.get("iniziato", ora) > 15:
                s["controllata"] = True
                if a["sirena"] and accesa(a["sirena"]) is not True:
                    avvisa_allarme("⚠️ La sirena non ha risposto: controlla il relè.", "sirena", colore="rosso")
            if ora >= s["fino"]:            # la sirena tace, l'allarme resta inserito
                spegni_uscite(a, [c for c in s["da_spegnere"] if c == a["sirena"]])
                s.update(fase="inserito", fino=ora + 60)
                avvisa_allarme("La sirena ha smesso, l'allarme resta inserito", "fine",
                               f"Sirena ferma dopo {a['minuti']} min, allarme sempre inserito · modalità {nome_modo(a, s['modo'])}",
                               colore_modo(a, s["modo"]))
        # quello che e stato acceso dall'allarme va spento davvero: si insiste finche risponde
        if s["fase"] not in ("allarme",) and s["da_spegnere"]:
            resta = []
            for chiave in s["da_spegnere"]:
                sirena = chiave == a["sirena"]
                if s["modo"] and not sirena:
                    resta.append(chiave)        # le luci restano accese finche non si disinserisce
                else:
                    spento = accesa(chiave) is False
                    # per un minuto si insiste; per la sirena, se non conferma, altri 9 minuti
                    if (ora < s["fino"] and not (spento and ora >= s["fino"] - 45)) or \
                            (sirena and not spento and ora < s["fino"] + 540):
                        resta.append(chiave)
                        if not spento and ora - spenta_chiesta.get(chiave, 0) > 10:
                            spenta_chiesta[chiave] = ora
                            comanda_uscita(chiave, False)
                    elif sirena and not spento:
                        avvisa_allarme("⚠️ La sirena potrebbe essere ancora accesa: controlla il relè.", "sirena")
            s["da_spegnere"] = resta
        if json.dumps(s) != prima:
            salva_allarme(a)


spenta_chiesta = {}


def segui_allarme():
    while True:
        try:
            giro_allarme()
        except Exception as e:
            print("Errore nell'allarme:", repr(e), flush=True)
        time.sleep(.5)


def impronta_pin(pin, sale):
    return hashlib.pbkdf2_hmac("sha256", pin.encode(), bytes.fromhex(sale), 100000).hex()


def controlla_pin(a, pin):
    if not a["pin"]:
        return
    ora = time.time()
    tentativi_pin[:] = [t for t in tentativi_pin if ora - t < 60]
    if len(tentativi_pin) >= 5:
        raise HTTPException(429, "Troppi PIN sbagliati: aspetta un minuto")
    if not hmac.compare_digest(impronta_pin(pin, a["sale"]), a["pin"]):
        tentativi_pin.append(ora)
        annota("allarme", "PIN sbagliato" if len(tentativi_pin) < 5 else "Troppi PIN sbagliati: tastiera bloccata per un minuto", "rosso")
        raise HTTPException(403, "PIN sbagliato")


class Orario(BaseModel):
    giorni: list[int]
    ora: str
    modo: str


class Parziale(BaseModel):
    id: str
    nome: str
    icona: str = "luna"
    colore: str = "blu"
    sensori: list[str] = []


class Avviso(BaseModel):
    come: str = "suono"
    suono: str = "sirena"
    forte: bool = True


class ConfAllarme(BaseModel):
    avviso: Avviso | None = None
    pin: str = ""
    totale: list[str] = []
    parziali: list[Parziale] = []
    uscita: int = 30
    entrata: int = 30
    sirena: str = ""
    minuti: int = 3
    luci: list[str] = []
    orari: list[Orario] = []


class Inserimento(BaseModel):
    modo: str
    conferma: bool = False
    escludi: list[str] = []         # solo per questa volta


class Esclusione(BaseModel):
    id: str
    escluso: bool


class Pin(BaseModel):
    pin: str = ""
    nuovo: str = ""


@app.get("/api/allarme")
def api_allarme():
    with allarme_blocco:
        a = leggi_allarme()
    s = a["stato"]
    # dopo il disinserimento la memoria resta solo se la sirena ha suonato davvero
    scattati = s["scattati"] if s["modo"] or s["sirene"] else []
    return {"scattati": scattati, "esclusi": a["esclusi"], "esclusi_ora": s["esclusi_ora"], "modo": s["modo"], "fase": s["fase"], "causa": s["causa"], "mancano": max(0, round(s["fino"] - time.time())),
            "conf": {k: a[k] for k in ("modi", "parziali", "uscita", "entrata", "sirena", "minuti", "luci", "orari")},
            "ha_pin": bool(a["pin"]), "senza_pin": conf_schermo()["senza_pin"], "sensori": sorted(sensori_allarme(), key=lambda x: a["ordine"].index(x["id"]) if x["id"] in a["ordine"] else len(a["ordine"])), "uscite": uscite_allarme(),
            "telegram": bool(leggi_json(FILE_TELEGRAM, {}).get("chat")), "avviso": scelta_avviso(), "suoni": SUONI,
            "suoneria": {"attivo": bool(leggi_json(FILE_NTFY, {}).get("attivo")), "via": via_avvisi(leggi_json(FILE_NTFY, {}))}}


@app.post("/api/allarme/inserisci")
def api_inserisci(i: Inserimento, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with allarme_blocco:
        a = leggi_allarme()
        if not a["modi"].get(i.modo):
            raise HTTPException(400, "Scegli prima quali sensori partecipano a questo modo, poi Salva")
        if a["stato"]["modo"]:
            raise HTTPException(409, "L'allarme è già inserito: disinseriscilo prima")
        aperti = [x for x in sensori_allarme() if x["attivo"] and x["id"] in a["modi"][i.modo] and x["id"] not in a["esclusi"]]
        if aperti and not i.conferma:
            return {"aperti": aperti}
        inserisci(a, i.modo, [x for x in i.escludi if x in a["modi"][i.modo]])
        salva_allarme(a)
    return {"ok": True}


@app.post("/api/allarme/escludi")
def api_escludi(e: Esclusione, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with allarme_blocco:
        a = leggi_allarme()
        if a["stato"]["modo"]:
            raise HTTPException(409, "Disinserisci l'allarme per escludere o riammettere un sensore")
        if e.id not in {x["id"] for x in sensori_allarme()}:
            raise HTTPException(404, "sensore sconosciuto")
        a["esclusi"] = [x for x in a["esclusi"] if x != e.id] + ([e.id] if e.escluso else [])
        salva_allarme(a)
    annota("allarme", f"Sensore {'escluso' if e.escluso else 'riammesso'}: {dispositivi.get(e.id, {}).get('name', e.id)}", "grigio")
    return {"ok": True}


class OrdineSensori(BaseModel):
    ids: list[str]


@app.post("/api/allarme/ordine")
def api_ordine_sensori(o: OrdineSensori, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with allarme_blocco:
        a = leggi_allarme()
        if a["stato"]["modo"]:
            raise HTTPException(409, "Disinserisci l'allarme per spostare i sensori")
        veri = {x["id"] for x in sensori_allarme()}
        a["ordine"] = [x for x in dict.fromkeys(o.ids) if x in veri]
        salva_allarme(a)
    return {"ok": True}


@app.post("/api/allarme/disinserisci")
def api_disinserisci(p: Pin, x_casa: str = Header(default=""), richiesta: Request = None):
    controlla_origine(x_casa)
    with allarme_blocco:
        a = leggi_allarme()
        if (dallo_schermo(richiesta) or da_app(richiesta)) and not a["pin"] and not conf_schermo()["senza_pin"]:
            raise HTTPException(403, "Per disinserire da questo schermo serve un PIN: impostalo dal telefono, in Allarme > Impostazioni allarme")
        controlla_pin(a, p.pin)
        chi = "dallo schermo" if dallo_schermo(richiesta) else "dall'app" if da_app(richiesta) else "dal pannello"
        disinserisci(a, chi + (" con PIN" if a["pin"] else ""))
        salva_allarme(a)
    return {"ok": True}


@app.post("/api/allarme/configura")
def api_configura_allarme(c: ConfAllarme, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with allarme_blocco:
        a = leggi_allarme()
        controlla_pin(a, c.pin)
        if a["stato"]["modo"]:
            raise HTTPException(409, "Disinserisci l'allarme prima di cambiarlo")
        sensori = {x["id"] for x in sensori_allarme()}
        uscite = {x["chiave"] for x in uscite_allarme()}
        if not (0 <= c.uscita <= 300 and 0 <= c.entrata <= 300 and 1 <= c.minuti <= 15):
            raise HTTPException(400, "tempi non validi")
        if (c.sirena and c.sirena not in uscite) or any(x not in uscite for x in c.luci) or c.sirena in c.luci:
            raise HTTPException(400, "Controlla sirena e luci: la sirena non può essere anche una luce")
        if c.avviso and (c.avviso.come not in COME_AVVISA or c.avviso.suono not in dict(SUONI)):
            raise HTTPException(400, "suono non valido")
        ids = [m.id for m in c.parziali]
        nomi = [m.nome.strip() for m in c.parziali]
        if len(ids) > 6:
            raise HTTPException(400, "Al massimo 6 modalità parziali")
        if len(set(ids)) != len(ids) or any(not re.fullmatch(r"[a-z0-9]{1,20}", x) or x in ("totale", "spento") for x in ids):
            raise HTTPException(400, "modalità non valida")
        if any(not 1 <= len(n) <= 24 for n in nomi) or len({n.lower() for n in (*nomi, "Totale")}) != len(nomi) + 1:
            raise HTTPException(400, "Dai a ogni modalità un nome diverso (al massimo 24 lettere)")
        if any(m.icona not in ICONE_MODO or m.colore not in COLORI_MODO for m in c.parziali):
            raise HTTPException(400, "modalità non valida")
        for o in c.orari:
            if o.modo not in ("totale", "spento", *ids) or not re.fullmatch(r"([01]\d|2[0-3]):[0-5]\d", o.ora) \
                    or not o.giorni or any(g not in range(7) for g in o.giorni):
                raise HTTPException(400, "orario non valido")
        modi = {"totale": [x for x in c.totale if x in sensori],
                **{m.id: [x for x in m.sensori if x in sensori] for m in c.parziali}}
        a.update(modi=modi, parziali=[{"id": m.id, "nome": m.nome.strip(), "icona": m.icona, "colore": m.colore} for m in c.parziali],
                 uscita=c.uscita, entrata=c.entrata, sirena=c.sirena, minuti=c.minuti, luci=c.luci,
                 orari=[{"giorni": sorted(set(o.giorni)), "ora": o.ora, "modo": o.modo} for o in c.orari[:20]])
        if c.avviso:
            a["avviso"] = {"come": c.avviso.come, "suono": c.avviso.suono, "forte": c.avviso.forte}
        # quello che e stato tolto dall'allarme non va piu spento
        a["stato"]["da_spegnere"] = [x for x in a["stato"]["da_spegnere"] if x == c.sirena or x in c.luci]
        salva_allarme(a)
    annota("allarme", "Configurazione dell'allarme modificata", "grigio")
    novita_avvisi()          # l'app in ascolto prende subito il suono nuovo
    return {"ok": True}


@app.get("/api/suono/{nome}.wav")
def api_suono(nome: str):
    if nome not in dict(SUONI):
        raise HTTPException(404, "suono sconosciuto")
    return Response(suono_pronto(nome), media_type="audio/wav")


@app.post("/api/allarme/pin")
def api_pin(p: Pin, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with allarme_blocco:
        a = leggi_allarme()
        controlla_pin(a, p.pin)
        if p.nuovo and not re.fullmatch(r"\d{4,8}", p.nuovo):
            raise HTTPException(400, "Il PIN è di 4-8 cifre")
        a["sale"] = os.urandom(16).hex() if p.nuovo else ""
        a["pin"] = impronta_pin(p.nuovo, a["sale"]) if p.nuovo else ""
        salva_allarme(a)
    annota("allarme", "PIN dell'allarme impostato" if p.nuovo else "PIN dell'allarme tolto", "grigio")
    return {"ok": True}


# ---------------------------------------------------------------- avvisi importanti su Telegram
FILE_ALLARMI = CARTELLA / "allarmi.json"
# chiave -> (nome, spiegazione, attivo se non si sceglie, soglia: (domanda, unita, valori, proposto))
ALLARMI = {
    "rele": ("Relè del riscaldamento non risponde", "Caldaia o valvole, con il termostato o l'antigelo inseriti", False,
             ("Avvisami dopo", "min", (1, 2, 5, 10, 15, 30), 1)),
    "gateway": ("Zigbee fermo", "La chiavetta o Zigbee2MQTT non rispondono", True, ("Avvisami dopo", "min", (3, 5, 10, 15, 30, 60), 3)),
    "muto": ("Dispositivo che non risponde", "Prese, luci e relè", False, ("Avvisami dopo", "min", (5, 10, 15, 30, 60, 120, 360), 5)),
    "sensore": ("Sensore di temperatura che tace", "Nessun dato dal sensore", False,
                ("Avvisami dopo", "min", (30, 60, 120, 180, 360, 720, 1440), 120)),
    "freddo": ("Stanza troppo fredda", "Stanze del termostato, se dura 10 minuti", False,
               ("Sotto", "°", (3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16), 7)),
    "lento": ("Riscaldamento che non ce la fa", "Una stanza chiede caldo e non arriva alla temperatura", False,
              ("Avvisami dopo", "ore", (1, 2, 3, 4, 5, 6, 8, 12), 3)),
    "pila": ("Pila quasi scarica", "Sensori a pila", True, ("Sotto", "%", (5, 10, 15, 20, 25, 30, 40, 50), 15)),
    "porte": ("Porta o finestra lasciata aperta", "Sensori di apertura", False,
              ("Aperta da", "min", (1, 2, 5, 10, 15, 20, 30, 60, 120), 10)),
}
allarmi_da = {}      # problema -> da quando c'e


def scelte_allarmi():
    salvate = leggi_json(FILE_ALLARMI, {}).get("scelte", {})
    return {k: bool(salvate.get(k, v[2])) for k, v in ALLARMI.items()}


def soglie_allarmi():
    salvate = leggi_json(FILE_ALLARMI, {}).get("valori", {})
    return {k: salvate[k] if salvate.get(k) in v[3][2] else v[3][3] for k, v in ALLARMI.items()}


def attesa_allarme(tipo, soglie):
    """Secondi che il problema deve durare prima di scrivere."""
    if tipo in ("rele", "gateway", "muto", "porte"):
        return soglie[tipo] * 60
    return soglie[tipo] * 3600 if tipo == "lento" else 600 if tipo == "freddo" else 0


def durata(minuti):
    ore, m = divmod(int(minuti), 60)
    pezzi = ([f"{ore} or{'a' if ore == 1 else 'e'}"] if ore else []) + ([f"{m} minut{'o' if m == 1 else 'i'}"] if m or not ore else [])
    return " e ".join(pezzi)


def problemi():
    """"categoria:chi" -> (messaggio, messaggio quando si risolve), per quello che non va adesso."""
    foto, soglie = api_stato(), soglie_allarmi()
    schede, t = foto["dispositivi"], foto["termostato"]
    guai = {}
    riscaldamento = set()
    for r in termostato["caldaia"] + [r for z in termostato["zone"] for r in z["rele"]]:
        riscaldamento.add(r["id"])
        if (termostato["attivo"] or termostato["antigelo"]) and rele_guasto(r["id"], r["dp"]):
            nome = dispositivi.get(r["id"], {}).get("name", "relè eliminato")
            guai["rele:" + r["id"]] = (f"Il relè «{nome}» non risponde e il riscaldamento è inserito: controlla che sia alimentato.",
                                      f"Il relè «{nome}» è tornato a rispondere.")
    if COORDINATORE in dispositivi and not ponte.online:
        guai["gateway:z2m"] = ("Zigbee non risponde: controlla la chiavetta. Sensori e relè Zigbee sono fermi.", "Zigbee è tornato a funzionare.")
    for d in schede:
        nome, ident = d["nome"], d["id"]
        if d["interruttori"] and not d["ok"] and ident not in riscaldamento and (ponte.online or not d["z2m"]):
            guai["muto:" + ident] = (f"«{nome}» non risponde: controlla che sia alimentato.", f"«{nome}» è tornato a rispondere.")
        if d["eta"] is not None and d["eta"] > soglie["sensore"] * 60 and any(m.startswith("Temperatura") for m in d["misure"]):
            guai["sensore:" + ident] = (f"Il sensore «{nome}» non si fa sentire da {durata(d['eta'] // 60)}: controlla pila e distanza.",
                                       f"Il sensore «{nome}» si è fatto risentire.")
        for misura in d["misure"]:
            m = re.fullmatch(r"Batteria: ([\d.]+) ?%", misura)
            if m and float(m.group(1)) < soglie["pila"]:
                guai["pila:" + ident] = (f"La pila di «{nome}» è quasi scarica ({float(m.group(1)):g}%).", f"La pila di «{nome}» è di nuovo carica.")
        if d["contatto"] is True:
            guai["porte:" + ident] = (f"«{nome}» è aperta da più di {durata(soglie['porte'])}.", f"«{nome}» è stata chiusa.")
    for z in t["zone"]:
        nome, temp = z["nome"], z["temp"]
        if not z["buono"] or temp is None:
            continue
        if temp < soglie["freddo"]:
            guai["freddo:" + z["id"]] = (f"In «{nome}» ci sono solo {temp}°, sotto i {soglie['freddo']}° scelti.", f"In «{nome}» la temperatura è risalita a {temp}°.")
        rif = riferimento()
        if z["scalda"] and temp < z["obiettivo"] - 0.5 and (not rif or rif["id"] == z["id"]):
            guai["lento:" + z["id"]] = (f"«{nome}» chiede caldo da {soglie['lento']} or{'a' if soglie['lento'] == 1 else 'e'} ma è a {temp}° invece di {z['obiettivo']}°: controlla caldaia e finestre.",
                                       f"«{nome}» non è più in difficoltà ({temp}°).")
    return guai


def controlla_allarmi():
    """Un messaggio quando il problema comincia e uno quando finisce."""
    conf = leggi_json(FILE_TELEGRAM, {})
    if not conf.get("chat"):
        return
    guai, scelte, ora = problemi(), scelte_allarmi(), time.time()
    soglie = soglie_allarmi()
    inviati = leggi_json(FILE_ALLARMI, {}).get("inviati", {})
    for chiave in set(allarmi_da) - set(guai):
        del allarmi_da[chiave]
    nuovi = dict(inviati)
    for chiave, (testo, risolto) in guai.items():
        tipo = chiave.split(":", 1)[0]
        allarmi_da.setdefault(chiave, ora)
        if scelte[tipo] and chiave not in inviati and ora - allarmi_da[chiave] >= attesa_allarme(tipo, soglie):
            if manda_allarme("⚠️ " + testo):
                nuovi[chiave] = risolto
    for chiave, risolto in inviati.items():
        if chiave not in guai and (not scelte.get(chiave.split(":", 1)[0]) or manda_allarme("✅ " + risolto)):
            nuovi.pop(chiave)
    if nuovi != inviati:
        with blocco:
            salvato = leggi_json(FILE_ALLARMI, {})
            salvato["inviati"] = nuovi
            FILE_ALLARMI.write_text(json.dumps(salvato, ensure_ascii=False), encoding="utf-8")


def manda_allarme(testo):
    try:
        invia_telegram(f"{nome_pannello()}: {testo}")
    except RuntimeError as e:
        print("Avviso non inviato:", e, flush=True)
        return False          # si riprova al prossimo giro
    annota("avvisi", testo)
    return True


def segui_allarmi():
    time.sleep(120)           # dopo l'avvio i dispositivi devono farsi vivi
    while True:
        try:
            controlla_allarmi()
        except Exception as e:
            print("Errore negli avvisi:", repr(e), flush=True)
        time.sleep(30)


class Allarme(BaseModel):
    k: str
    attivo: bool | None = None
    valore: int | None = None


@app.get("/api/allarmi")
def api_allarmi():
    scelte, soglie = scelte_allarmi(), soglie_allarmi()
    return {"telegram": bool(leggi_json(FILE_TELEGRAM, {}).get("chat")),
            "allarme": [{"k": k, "nome": v[0], "aiuto": v[1], "attivo": scelte_avvisi_allarme()[k]} for k, v in AVVISI_ALLARME.items()],
            "voci": [{"k": k, "nome": v[0], "aiuto": v[1], "attivo": scelte[k], "domanda": v[3][0], "valore": soglie[k],
                      "opzioni": [[n, durata(n) if v[3][1] == "min" else f"{n} or{'a' if n == 1 else 'e'}" if v[3][1] == "ore" else f"{n}{v[3][1]}"]
                                  for n in v[3][2]]} for k, v in ALLARMI.items()]}


@app.post("/api/allarmi")
def api_salva_allarme(a: Allarme, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if a.k in AVVISI_ALLARME and a.attivo is not None:
        with blocco:
            salvato = leggi_json(FILE_ALLARMI, {})
            salvato.setdefault("allarme", {})[a.k] = a.attivo
            FILE_ALLARMI.write_text(json.dumps(salvato, ensure_ascii=False), encoding="utf-8")
        return {"ok": True}
    if a.k not in ALLARMI or (a.valore is not None and a.valore not in ALLARMI[a.k][3][2]):
        raise HTTPException(400, "avviso o valore sconosciuto")
    with blocco:
        salvato = leggi_json(FILE_ALLARMI, {})
        if a.attivo is not None:
            salvato.setdefault("scelte", {})[a.k] = a.attivo
        if a.valore is not None:
            salvato.setdefault("valori", {})[a.k] = a.valore
        # cambiata la scelta si riparte da capo, senza messaggi di "risolto" fuori luogo
        salvato["inviati"] = {c: t for c, t in salvato.get("inviati", {}).items() if c.split(":", 1)[0] != a.k}
        FILE_ALLARMI.write_text(json.dumps(salvato, ensure_ascii=False), encoding="utf-8")
    return {"ok": True}


def prepara_azione(a, n):
    """Controlla una delle cose da fare e la trasforma in quella da salvare."""
    if a.tipo == "telegram":
        return {"tipo": "telegram", "testo": "manda un messaggio Telegram"}
    if a.tipo == "temperatura":
        gradi = temperatura_valida(a.gradi)
        stanze, valvole = list(dict.fromkeys(a.stanze)), list(dict.fromkeys(a.valvole))
        nomi = {z["id"]: z["nome"] for z in termostato["zone"]}
        nomi["casa"] = "Casa"
        if any(x not in nomi for x in stanze):
            raise HTTPException(400, "una delle stanze scelte non esiste più")
        if any(not dp_testina(dispositivi.get(x)) for x in valvole):
            raise HTTPException(400, "una delle valvole scelte non è disponibile")
        if not stanze and not valvole:
            raise HTTPException(400, "spunta almeno un termostato o una valvola")
        a_chi = [nomi[x] for x in stanze] + [dispositivi[x].get("name", "valvola") for x in valvole]
        return {"tipo": "temperatura", "gradi": gradi, "stanze": stanze, "valvole": valvole,
                "testo": f"imposta {gradi_scritti(gradi)} a {', '.join(a_chi)}"}
    if a.tipo == "scenario":
        s = next((s for s in scenari_tuya if s["id"] == a.bersaglio), None)
        if not s:
            raise HTTPException(400, "scenario sconosciuto")
        return {"tipo": "scenario", "id": s["id"], "casa": s["casa"], "testo": f"avvia lo scenario {s['nome']}"}
    if a.bersaglio == n.sensore and a.dp_azione == n.dp:
        raise HTTPException(400, "l'azione non puo comandare lo stesso interruttore della condizione")
    d = dispositivi.get(a.bersaglio)
    if not d or not isinstance(stati.get(a.bersaglio, {}).get("dps", {}).get(a.dp_azione), bool):
        raise HTTPException(400, "scegli un interruttore disponibile")
    presa = (d.get("mapping") or {}).get(a.dp_azione, {}).get("code", "")
    testo = f"{'accendi' if a.acceso else 'spegni'} {d.get('name', '')}"
    if presa.startswith("switch_"):
        testo += f" ({nome_tasto(d['id'], a.dp_azione, presa)})"
    return {"tipo": "dispositivo", "id": d["id"], "dp": a.dp_azione, "acceso": a.acceso, "testo": testo}


class Rele(BaseModel):
    id: str
    dp: str
    quando: str = "freddo"      # "freddo" = si chiude per scaldare, "raggiunta" = al contrario
    tipo: str = "rele"


class Fascia(BaseModel):
    giorni: list[int]
    dalle: str
    alle: str
    temp: float


def togli_tocchi():
    for x in termostato["zone"] + [termostato["casa"]]:
        x.pop("tocco", None)
        x.pop("pausa", None)


class Zona(BaseModel):
    id: str = ""
    nome: str
    sensore: str
    centrale: bool = False
    rele: list[Rele] = []
    testine: list[str] = []
    chiama: bool | None = None      # la stanza accende la caldaia?


class OrariCasa(BaseModel):
    base: float = 17
    fasce: list[Fascia] = []


class Generale(BaseModel):
    attivo: bool
    caldaia: list[Rele] = []
    ritardo: int | None = None     # secondi di attesa della caldaia
    centralizzato: bool | None = None
    antigelo: bool | None = None
    gelo_sensore: str | None = None


class Ritocco(BaseModel):
    comando: str                # "imposta", "modo", "elimina"
    modo: str = ""
    temp: float = 0


def controlla_rele(elenco):
    puliti = {}
    for r in elenco:
        if r.quando not in ("freddo", "raggiunta") or r.tipo not in TIPI_RELE:
            raise HTTPException(400, "relè non valido")
        if not isinstance(stati.get(r.id, {}).get("dps", {}).get(r.dp), bool) and not any(
                (x["id"], x["dp"]) == (r.id, r.dp)
                for z in termostato["zone"] + [{"rele": termostato["caldaia"]}] for x in z["rele"]):
            raise HTTPException(400, "un relè scelto non è disponibile")
        if (r.id, r.dp) in puliti:
            raise HTTPException(400, "hai scelto due volte lo stesso relè")
        puliti[(r.id, r.dp)] = {"id": r.id, "dp": r.dp, "quando": r.quando, "tipo": r.tipo}
    return list(puliti.values())


def imposta_gradi(z, nuova):
    """Un comando a mano: con il programma vale fino al prossimo cambio, in manuale resta."""
    z.pop("tocco", None)
    z.pop("pausa", None)
    _, prossimo = obiettivo(z, time.time())
    if z["modo"] == "programma" and prossimo:
        z["forzata"] = {"temp": nuova, "fino": prossimo[0]}
    elif z["modo"] == "programma":                 # programma senza cambi: si ritocca la base
        z["base"] = nuova
    else:
        z["manuale"] = nuova


def temperatura_valida(t):
    if not 5 <= t <= 30:
        raise HTTPException(400, "la temperatura va da 5 a 30 gradi")
    return round(t * 10) / 10


def controlla_fasce(elenco):
    fasce, orario_valido = [], "([01][0-9]|2[0-3]):[0-5][0-9]"
    if len(elenco) > 50:
        raise HTTPException(400, "troppe fasce")
    for f in elenco:
        giorni = sorted(set(f.giorni))
        if not giorni or any(g not in range(7) for g in giorni):
            raise HTTPException(400, "scegli almeno un giorno per ogni fascia")
        if not re.fullmatch(orario_valido, f.dalle) or not re.fullmatch(orario_valido, f.alle):
            raise HTTPException(400, "controlla gli orari delle fasce")
        fasce.append({"giorni": giorni, "dalle": f.dalle, "alle": f.alle, "temp": temperatura_valida(f.temp)})
    return sorted(fasce, key=lambda f: (f["giorni"], f["dalle"]))


@app.post("/api/termostato/casa")
def api_orari_casa(o: OrariCasa, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with blocco:
        termostato["casa"].update(base=temperatura_valida(o.base), fasce=controlla_fasce(o.fasce))
        senza_ritocchi(termostato["casa"])
        salva_termostato()
    regola_termostato()
    return {"ok": True}


@app.post("/api/termostato/generale")
def api_termostato_generale(g: Generale, x_casa: str = Header(default=""), richiesta: Request = None):
    controlla_origine(x_casa)
    if dallo_schermo(richiesta):                # dal monitor: acceso, centralizzato o per stanza, antigelo; caldaia e sensori no
        with blocco:
            if g.antigelo and not termostato["gelo_sensore"]:
                raise HTTPException(400, "associa prima un sensore di temperatura esterno")
            termostato["attivo"] = g.attivo
            if g.antigelo is not None:
                termostato["antigelo"] = g.antigelo
            if g.centralizzato is not None:
                termostato["centralizzato"] = g.centralizzato
                for x in termostato["zone"] + [termostato["casa"]]:
                    senza_ritocchi(x)
            if not g.attivo:
                togli_tocchi()
            salva_termostato()
        regola_termostato()
        return {"ok": True}
    with blocco:
        termostato["caldaia"] = controlla_rele(g.caldaia)
        termostato["attivo"] = g.attivo
        if g.ritardo is not None:
            termostato["ritardo"] = min(900, max(0, g.ritardo))
        if g.gelo_sensore is not None:
            if g.gelo_sensore and letture(g.gelo_sensore)[0] is None:
                raise HTTPException(400, "questo sensore non sta dando la temperatura: riprova tra poco")
            termostato["gelo_sensore"] = g.gelo_sensore
            if not g.gelo_sensore:          # tolto il sensore, l'antigelo torna spento come all'inizio
                termostato["antigelo"] = False
                gelo_fuori["attivo"] = False
        if g.antigelo and not termostato["gelo_sensore"]:
            raise HTTPException(400, "associa prima un sensore di temperatura esterno")
        if g.antigelo is not None:
            termostato["antigelo"] = g.antigelo
        if g.centralizzato is not None:
            termostato["centralizzato"] = g.centralizzato
            for x in termostato["zone"] + [termostato["casa"]]:
                senza_ritocchi(x)
        if not g.attivo:
            togli_tocchi()
        salva_termostato()
    regola_termostato()
    return {"ok": True}


@app.post("/api/termostato/zona")
def api_salva_zona(z: Zona, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with blocco:
        nome = z.nome.strip()[:40]
        if not nome:
            raise HTTPException(400, "scrivi il nome della stanza")
        vecchia = next((x for x in termostato["zone"] if x["id"] == z.id), None)
        if z.id and not vecchia:
            raise HTTPException(404, "questa stanza non esiste più")
        if letture(z.sensore)[0] is None and not (vecchia and vecchia["sensore"] == z.sensore):
            raise HTTPException(400, "scegli un sensore di temperatura")
        testine = list(dict.fromkeys(z.testine))
        for ident in testine:
            if not dp_testina(dispositivi.get(ident)) and ident not in (vecchia or {}).get("testine", []):
                raise HTTPException(400, "una testina scelta non è disponibile")
            altra = next((x["nome"] for x in termostato["zone"] if x["id"] != z.id and ident in x.get("testine", [])), None)
            if altra and ident not in (vecchia or {}).get("testine", []):
                raise HTTPException(400, f"questa testina è già nella stanza «{altra}»: toglila da lì prima")
        zona = {"id": z.id or uuid.uuid4().hex, "nome": nome, "sensore": z.sensore, "centrale": z.centrale,
                "manuale": vecchia["manuale"] if vecchia else 20, "base": vecchia["base"] if vecchia else 17,
                "rele": controlla_rele(z.rele),
                "fasce": vecchia["fasce"] if vecchia else [dict(f) for f in FASCE_CASA], "testine": testine,
                "modo": vecchia["modo"] if vecchia else "programma",
                "chiama": z.chiama if z.chiama is not None else (vecchia or {}).get("chiama", True)}
        if z.centrale:
            for x in termostato["zone"]:
                x["centrale"] = False
        if vecchia:
            termostato["zone"][termostato["zone"].index(vecchia)] = zona
        else:
            termostato["zone"].append(zona)
        termostato["nascosti"] = [x for x in termostato.get("nascosti", []) if x != z.sensore]
        riprendi_valvole([zona, vecchia or {}])
        salva_termostato()
    regola_termostato()
    return {"ok": True}


@app.post("/api/termostato/zona/{ident}/orari")
def api_orari_zona(ident: str, o: OrariCasa, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with blocco:
        z = next((x for x in termostato["zone"] if x["id"] == ident), None)
        if not z:
            raise HTTPException(404, "stanza sconosciuta")
        z.update(base=temperatura_valida(o.base), fasce=controlla_fasce(o.fasce))
        senza_ritocchi(z)
        salva_termostato()
        annota("termostato", f"{z['nome']}: orari modificati")
    regola_termostato()
    return {"ok": True}


class CopiaOrari(OrariCasa):
    stanze: list[str]


@app.post("/api/termostato/copia")
def api_copia_orari(o: CopiaOrari, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with blocco:
        base, fasce = temperatura_valida(o.base), controlla_fasce(o.fasce)
        for ident in o.stanze[:100]:
            sensore = ident[2:] if ident.startswith("s:") else None
            z = next((x for x in termostato["zone"] if x["id"] == ident or x["sensore"] == sensore), None)
            if not z and sensore in dispositivi and letture(sensore)[0] is not None:
                z = stanza_nuova(sensore)
            if not z:
                raise HTTPException(404, "una stanza scelta non esiste più")
            z.update(base=base, fasce=[dict(f) for f in fasce], modo="programma")
            senza_ritocchi(z)
        salva_termostato()
    regola_termostato()
    return {"ok": True}


def nascondi_sensore(sensore):
    termostato["nascosti"] = sorted(set(termostato.get("nascosti", [])) | {sensore})


def stanza_nuova(sensore):
    """La stanza che nasce toccando la scheda di un sensore: non accende nulla finche non si associa."""
    z = {"id": uuid.uuid4().hex, "nome": dispositivi[sensore].get("name", "Stanza")[:40], "sensore": sensore, "centrale": False,
         "manuale": 20, "base": 17, "rele": [], "testine": [], "fasce": [dict(f) for f in FASCE_CASA],
         "modo": "manuale", "chiama": False}
    termostato["zone"].append(z)
    return z


@app.post("/api/termostato/zona/{ident}")
def api_ritocco_zona(ident: str, r: Ritocco, x_casa: str = Header(default=""), richiesta: Request = None):
    controlla_origine(x_casa)
    if dallo_schermo(richiesta) and r.comando not in ("modo", "imposta"):
        raise HTTPException(403, "Questo si fa dal telefono o dal computer")
    with blocco:
        casa = termostato["casa"]
        z = casa if ident == "casa" else next((x for x in termostato["zone"] if x["id"] == ident), None)
        if not z and ident.startswith("s:") and r.comando == "elimina" and ident[2:] in dispositivi:
            nascondi_sensore(ident[2:])          # la scheda di un sensore senza stanza: si toglie dalla pagina
            annota("termostato", f"{dispositivi[ident[2:]].get('name', 'sensore')}: tolto dal termostato")
            salva_termostato()
            return {"ok": True}
        if not z and ident.startswith("s:") and r.comando in ("modo", "imposta") and not termostato["centralizzato"]:
            sensore = ident[2:]
            z = next((x for x in termostato["zone"] if x["sensore"] == sensore), None)
            if not z and sensore in dispositivi and letture(sensore)[0] is not None:
                z = stanza_nuova(sensore)
        if not z:
            raise HTTPException(404, "stanza sconosciuta")
        if r.comando == "elimina" and z is not casa:
            termostato["zone"].remove(z)
            chiedono.pop(ident, None)
            nascondi_sensore(z["sensore"])
        elif z is not casa and termostato["centralizzato"]:
            raise HTTPException(400, "in Centralizzato comanda Casa: passa a Per stanza per cambiarla")
        elif r.comando == "modo" and r.modo in MODI:
            z["modo"] = r.modo
            senza_ritocchi(z)
        elif r.comando == "imposta" and z["modo"] in ("programma", "manuale"):
            imposta_gradi(z, temperatura_valida(r.temp))
        else:
            raise HTTPException(400, "comando non valido")
        if r.comando == "elimina":
            annota("termostato", f"{z['nome']}: tolta dal termostato")
        else:
            nome = "Casa" if z is casa else z["nome"]
            riprendi_valvole(termostato["zone"] if z is casa else [z])
            annota("termostato", f"{nome}: " + (f"modo {r.modo}" if r.comando == "modo" else f"impostati {r.temp:.1f}°".replace(".", ",")))
        salva_termostato()
    regola_termostato()
    return {"ok": True}


class Rete(BaseModel):
    metodo: str             # "dinamico" oppure "statico"
    ip: str = ""
    prefisso: int = 24
    gateway: str = ""
    dns: str = ""


class Orologio(BaseModel):
    server: str
    zona: str
    ogni: int = 0


@app.get("/api/rete")
def api_rete():
    return stato_rete()


@app.post("/api/rete")
def api_cambia_rete(r: Rete, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if r.metodo == "dinamico":
        sistema("rete-applica", "dinamico")
    else:
        dns = [x for x in re.split("[ ,;]+", r.dns) if x] or [r.gateway.strip()]
        sistema("rete-applica", "statico", r.ip.strip(), str(r.prefisso), r.gateway.strip(), ",".join(dns))
    return {"ok": True}


@app.post("/api/rete/{comando}")
def api_esito_rete(comando: str, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if comando not in ("conferma", "annulla"):
        raise HTTPException(404, "comando sconosciuto")
    sistema("rete-" + comando)
    return {"ok": True}


# ---------------------------------------------------------------- monitor touch: pagina, permessi, impostazioni

FILE_SCHERMO = CARTELLA / "schermo.json"
PAGINE_MONITOR = ("termostato", "allarme", "energia", "luci", "prese")
SCORRIMENTI = ("animato", "subito", "spento")
PER_USCITA = ("sezioni", "ordine", "grandezza", "mouse", "scorri")      # queste si scelgono per HDMI e per DSI
USCITE_BASE = {
    "hdmi": {"sezioni": ["termostato", "allarme", "energia"], "ordine": list(PAGINE_MONITOR), "grandezza": "auto", "mouse": True, "scorri": "subito"},
    "dsi": {"sezioni": list(PAGINE_MONITOR), "ordine": list(PAGINE_MONITOR), "grandezza": "auto", "mouse": True, "scorri": "subito",
            "verso": "verticale", "capovolto": False, "luce": 80}}
SCHERMO_BASE = {"attivo": False, "sezioni": ["termostato", "allarme", "energia"], "ordine": list(PAGINE_MONITOR), "fermo": "orologio", "secondi": 60,
                "grandezza": "auto", "mouse": True, "senza_pin": False, "notte": False, "dalle": "23:00", "alle": "07:00",
                "saver": "orologio", "sensori": [], "nomi": {}, "foto_ogni": 30, "foto_ora": True, "foto_temp": False,
                "tema": "", "grafico": "", "colonne": "4",
                "uscita": "hdmi", "uscite": {}, "scorri": "subito", "suono": True, "click": 1, "volume": 70, "audio": "jack",
                "stanze": None, "tocco": {}}      # stanze None = tutte, fino al massimo; "" = come il pannello, finche non se ne sceglie uno per il monitor
SCREENSAVER = ("nero", "orologio", "temperature", "foto", "termostati")
STANZE_SALVASCHERMO = 6
AZIONI_TOCCO = ("scalda", "scenario", "niente")
MINUTI_TOCCO = (30, 60, 120, 0)            # 0 = fino al prossimo cambio del programma
FOTO_OGNI = (10, 30, 60, 300, 900)
FOTO_MASSIME, FOTO_PESO = 150, 3_000_000
CARTELLA_FOTO = CARTELLA / "foto"             # le immagini della cornice: non entrano nel backup
NOME_FOTO = re.compile("[0-9a-f]{16}[.]jpg")
schermo_visto = {"quando": 0, "l": 0, "a": 0}


def conf_schermo():
    salvate = leggi_json(FILE_SCHERMO, {})
    if not salvate.get("orologio"):                 # scelte della 0.2.9: si parte con l'orologio e la grandezza automatica
        salvate.pop("fermo", None)
        salvate.pop("grandezza", None)
    conf = {k: salvate.get(k, v) for k, v in SCHERMO_BASE.items()}
    uscite = {nome: dict(base, **((salvate.get("uscite") or {}).get(nome) or {})) for nome, base in USCITE_BASE.items()}
    if not salvate.get("uscite"):          # fino alla 0.2.26 c'era solo l'HDMI: cio che si era scelto resta li, nel nuovo ordine
        uscite["hdmi"].update({k: salvate[k] for k in ("sezioni", "grandezza", "mouse") if k in salvate})
    for u in uscite.values():
        u["ordine"] = [p for p in dict.fromkeys(u["ordine"]) if p in PAGINE_MONITOR]
        u["ordine"] += [p for p in PAGINE_MONITOR if p not in u["ordine"]]
        u["sezioni"] = [p for p in u["ordine"] if p in u["sezioni"]] or u["ordine"][:1]
    conf["uscite"] = uscite
    if conf["uscita"] not in uscite:
        conf["uscita"] = "hdmi"
    conf.update({k: uscite[conf["uscita"]][k] for k in PER_USCITA})      # in cima: quelle dell'uscita in uso
    return conf


def avvio_schermo(conf):
    """Cio che si decide solo quando lo schermo parte: se cambia, va riavviato."""
    dsi = conf["uscite"]["dsi"]
    return (conf["uscita"], conf["mouse"], (dsi["verso"], dsi["capovolto"]) if conf["uscita"] == "dsi" else None, conf["audio"])


def di_notte(conf, adesso):
    if not conf["notte"] or conf["dalle"] == conf["alle"]:
        return False
    ora = adesso.strftime("%H:%M")
    if conf["dalle"] < conf["alle"]:
        return conf["dalle"] <= ora < conf["alle"]
    return ora >= conf["dalle"] or ora < conf["alle"]


def tema_monitor(conf=None):
    scelto = (conf or conf_schermo())["tema"]
    return scelto if scelto in SCELTE_ASPETTO["tema"] else aspetto()["tema"]


def colonne_monitor(conf=None):
    scelto = (conf or conf_schermo())["colonne"]
    return scelto if scelto in SCELTE_ASPETTO["colonne"] else "4"


def con_tema_monitor(testo):
    """Sulle pagine mostrate dal monitor vale il suo tema, non quello scelto per telefono e computer."""
    testo = testo.replace('<html lang="it" ', f'<html lang="it" data-tema-pannello="{aspetto()["tema"]}" ', 1)
    testo = re.sub(r'(<html [^>]*? data-tema=")[a-z]+(")', lambda m: m[1] + tema_monitor() + m[2], testo, count=1)
    grafico = conf_schermo()["grafico"]        # lo stile del grafico scelto toccando il monitor
    if grafico in SCELTE_ASPETTO["grafico"]:
        testo = re.sub(r'(<html [^>]*? data-grafico=")[a-z]+(")', lambda m: m[1] + grafico + m[2], testo, count=1)
    testo = re.sub(r'(<html [^>]*? data-colonne=")\d+(")', lambda m: m[1] + colonne_monitor() + m[2], testo, count=1)
    return testo


def stile_di_sempre(testo):
    """Sul monitor il termostato resta com'e: gli stili di Aspetto sono per app, telefono e computer."""
    return testo.replace('<html lang="it" ', '<html lang="it" data-termo-fermo ', 1)


@app.get("/schermo", response_class=HTMLResponse)
def pagina_schermo_touch(richiesta: Request = None):
    """Il pannello come lo vede il monitor: solo termostato, energia e allarme, con tasti da dito."""
    app_ = da_app(richiesta)
    testo = con_tema_monitor(vesti(PAGINA)).replace('<html lang="it" ', '<html lang="it" data-tocco data-app="%s" ' % VERSIONE if app_ else '<html lang="it" data-tocco ', 1)
    if not app_:
        testo = stile_di_sempre(testo)
    extra = SCHERMO_EXTRA.replace("__CARATTERE__", CARATTERE_MONITOR) + (APP_SCHERMO if app_ else "")
    risposta = HTMLResponse(testo.replace("</body></html>", extra + "</body></html>"))
    if app_:
        con_biscotto(risposta, richiesta)          # finche l'app si usa, non chiede piu la password
    if richiesta is not None and da_dentro(richiesta):
        # tornando allo schermo si esce sempre dal pannello completo; il segno dice alle altre pagine che sono sul monitor
        risposta.delete_cookie("casa")
        risposta.set_cookie("casaschermo", "1", httponly=True, samesite="strict")
    return risposta


def di_schermo(richiesta):
    """La richiesta arriva dal monitor della Raspberry (anche dopo aver scritto la password)."""
    return richiesta is not None and da_dentro(richiesta) and richiesta.cookies.get("casaschermo") == "1"


def elenco_foto():
    try:
        trovate = [f for f in CARTELLA_FOTO.iterdir() if NOME_FOTO.fullmatch(f.name)]
    except OSError:
        return []
    return [f.name for f in sorted(trovate, key=lambda f: (f.stat().st_mtime, f.name))]


def nome_stanza(testo):
    """"Temperatura Garage" diventa "Garage": sotto i gradi basta il posto."""
    pulito = re.sub(r"^\s*(?:(?:sensore|sonda)\s+(?:di\s+)?)?(?:temperatura|temp|termometro)\b[\s.:·-]*(?:(?:della|del|di|in)\s+|dell['’]\s*)?",
                    "", testo, flags=re.I).strip()
    return pulito[:1].upper() + pulito[1:] if pulito else testo.strip()


def termometri():
    """I dispositivi che misurano una temperatura, fra cui scegliere quelli dello screensaver.
    "auto" e il nome da mostrare: la stanza della pagina Sensori, se manca quella del termostato, se manca il sensore."""
    stanze = {k: x.get("nome", "") for x in leggi_stanze()["stanze"] for k in x.get("dispositivi", [])}
    with blocco:
        zone = {z["sensore"]: z["nome"] for z in termostato["zone"]}
        elenco = []
        for k, d in list(dispositivi.items()):
            if k not in zone and not any((i or {}).get("code") in CODICI_TEMPERATURA for i in (d.get("mapping") or {}).values()):
                continue
            temp, _, buono = letture(k)
            nome = d.get("name", k)
            elenco.append({"id": k, "nome": nome, "auto": nome_stanza(stanze.get(k) or zone.get(k) or nome),
                           "temp": temp if buono else None})
    return sorted(elenco, key=lambda x: (x["auto"].lower(), x["nome"].lower()))


def temperature_scelte(conf):
    """Nome e gradi dei sensori scelti; due nella stessa stanza si distinguono con il nome del sensore."""
    tutti = {x["id"]: x for x in termometri()}
    scelti = [tutti[k] for k in conf["sensori"] if k in tutti]
    nomi = [conf["nomi"].get(x["id"]) or x["auto"] for x in scelti]
    return [{"nome": n, "sotto": x["nome"] if nomi.count(n) > 1 else "", "gradi": x["temp"]} for x, n in zip(scelti, nomi)]


def carte_stanze():
    """Tutte le stanze che possono andare sullo screensaver, com'e adesso il termostato. Da chiamare con il blocco."""
    st, ora = stato_termostato(), time.time()
    zone = {z["id"]: z for z in termostato["zone"]}

    def carta(z, ident, nome, sensore, fiamma, vera, riscalda):
        return {"id": ident, "nome": nome, "sensore": sensore, "temp": z.get("temp") if z.get("buono", True) else None,
                "umidita": z.get("umidita") if z.get("buono", True) else None, "fiamma": bool(fiamma), "acceso": acceso_dal_tocco(vera, ora),
                "resta": round(vera["tocco"]["fino"] - ora, 2) if acceso_dal_tocco(vera, ora) else None,
                "puo_scaldare": riscalda}

    if st["centralizzato"]:                     # comanda Casa: una scheda sola, col sensore di riferimento
        casa = st["casa"]
        rif = next((z for z in st["zone"] if z.get("centrale")), None) or (st["zone"] or [{}])[0]
        dati = {"temp": rif.get("temp"), "umidita": rif.get("umidita"), "buono": rif.get("buono", False)}
        return [carta(dati, "casa", "Casa", "", casa["fiamma"], termostato["casa"], bool(st["zone"]))]
    carte = []
    for z in st["zone"]:
        vera = zone[z["id"]]
        carte.append(carta(z, z["id"], z["nome"], z["sensore"], z["fiamma"], vera,
                           bool(vera.get("chiama", True) or vera["rele"] or vera.get("testine"))))
    for z in st["liberi"]:                      # sensori senza stanza: si vedono, ma non hanno niente da accendere
        carte.append(carta(z, z["id"], nome_stanza(z["nome"]), z["sensore"], False, {}, False))
    return carte


def carte_scelte(conf, carte):
    """Quelle da mostrare, nell'ordine scelto."""
    if conf["stanze"] is None or termostato["centralizzato"]:
        return carte[:STANZE_SALVASCHERMO]
    per_id = {c["id"]: c for c in carte}
    per_sensore = {c["sensore"]: c for c in carte}
    scelte = []
    for chiave in conf["stanze"]:          # un sensore scelto da solo e poi diventato stanza resta al suo posto
        c = per_id.get(chiave) or (per_sensore.get(chiave[2:]) if chiave.startswith("s:") else None)
        if c and c not in scelte:
            scelte.append(c)
    return scelte[:STANZE_SALVASCHERMO]


def tocco_di(conf, carta):
    """Cosa fa il tocco su quella scheda."""
    salvato = conf["tocco"].get(carta["id"]) or {}
    azione = salvato.get("azione") or ("scalda" if carta["puo_scaldare"] else "niente")
    if azione == "scalda" and not carta["puo_scaldare"]:
        azione = "niente"
    return {"azione": azione, "gradi": salvato.get("gradi", 21), "minuti": salvato.get("minuti", 120),
            "scenario": salvato.get("scenario")}


def stanze_monitor(conf):
    with blocco:
        return [dict(c, azione=tocco_di(conf, c)["azione"]) for c in carte_scelte(conf, carte_stanze())]


class UnTocco(BaseModel):
    id: str


@app.post("/api/schermo/tocco")
def api_tocco_stanza(x: UnTocco, x_casa: str = Header(default="")):
    """Il dito su una stanza dello screensaver: solo le stanze mostrate, e solo cio che e stato scelto per loro."""
    controlla_origine(x_casa)
    conf = conf_schermo()
    with blocco:
        carta = next((c for c in carte_scelte(conf, carte_stanze()) if c["id"] == x.id), None)
    if not carta:
        raise HTTPException(404, "questa stanza non è sullo screensaver")
    cosa = tocco_di(conf, carta)
    if cosa["azione"] == "scenario":
        s = cosa["scenario"]
        if not s:
            raise HTTPException(400, "Scegli lo scenario in Aspetto e screensaver")
        try:
            r = apri_cloud().cloudrequest(f"/v1.0/homes/{s['casa']}/scenes/{s['id']}/trigger", action="POST")
            controlla_risposta(r)
            if r.get("result") is False:
                raise RuntimeError("scenario non eseguito")
        except Exception as e:
            print("Scenario dal monitor non riuscito:", repr(e), flush=True)
            raise HTTPException(502, f"Scenario {s['nome']} non avviato")
        annota("termostato", f"{carta['nome']}: scenario {s['nome']} dal monitor")
        return {"ok": True, "messaggio": f"Scenario avviato: {s['nome']}", "stanze": stanze_monitor(conf)}
    if cosa["azione"] != "scalda":
        raise HTTPException(400, "su questa stanza il tocco non fa niente")
    with blocco:
        if not termostato["attivo"]:
            raise HTTPException(409, "Il termostato è spento")
        casa = x.id == "casa"
        z = termostato["casa"] if casa else next((y for y in termostato["zone"] if y["id"] == x.id), None)
        if not z:
            raise HTTPException(404, "questa stanza non esiste più")
        ora = time.time()
        prossimo = obiettivo_programma(z, ora)[1]
        fino = ora + cosa["minuti"] * 60 if cosa["minuti"] else prossimo[0] if prossimo else ora + 7200
        if acceso_dal_tocco(z, ora):
            del z["tocco"]
            # se anche senza il tocco starebbe scaldando, la si ferma davvero per lo stesso tempo
            voluta = obiettivo_programma(z, ora)[0]
            rif = riferimento()
            sensori = [rif["sensore"]] if casa and rif else [y["sensore"] for y in termostato["zone"]] if casa else [z["sensore"]]
            if voluta is not None and any(ok and t < voluta for t, _, ok in map(letture, sensori)):
                z["pausa"] = fino
            annota("termostato", f"{carta['nome']}: spenta dal monitor")
        else:
            z.pop("pausa", None)
            z["tocco"] = {"temp": cosa["gradi"], "fino": fino}
            annota("termostato", f"{carta['nome']}: accesa dal monitor a {gradi_scritti(cosa['gradi'])} fino alle "
                   + time.strftime("%H:%M", time.localtime(fino)))
        riprendi_valvole(termostato["zone"] if casa else [z])
        salva_termostato()
    regola_termostato()
    return {"ok": True, "stanze": stanze_monitor(conf)}


class SceltaTocco(BaseModel):
    azione: str
    gradi: float = 21
    minuti: int = 120
    scenario: str = ""


class Screensaver(BaseModel):
    fermo: str
    secondi: int
    saver: str
    sensori: list[str] = []
    nomi: dict[str, str] | None = None      # nomi scritti a mano per lo screensaver; se mancano restano
    foto_ogni: int = 30
    foto_ora: bool = True
    foto_temp: bool = False
    notte: bool = False
    dalle: str = "23:00"
    alle: str = "07:00"
    stanze: list[str] | None = None             # se manca restano quelle di prima
    tocco: dict[str, SceltaTocco] | None = None  # solo le stanze cambiate


class UnaFoto(BaseModel):
    nome: str


@app.get("/api/screensaver")
def api_screensaver():
    conf = conf_schermo()
    with blocco:
        carte = carte_stanze()
        scelte = [c["id"] for c in carte_scelte(conf, carte)]
        scenari = [{"id": s["id"], "nome": s["nome"]} for s in scenari_tuya]
    return {"conf": conf, "sensori": termometri(), "foto": elenco_foto(), "massime": FOTO_MASSIME,
            "installato": SERVIZIO_SCHERMO.exists(), "scenari": scenari, "scelte": scelte,
            "centralizzato": termostato["centralizzato"], "massime_stanze": STANZE_SALVASCHERMO,
            "stanze": [{"id": c["id"], "nome": c["nome"], "temp": c["temp"], "puo_scaldare": c["puo_scaldare"],
                        "tocco": tocco_di(conf, c)} for c in carte]}


@app.post("/api/screensaver")
def api_salva_screensaver(x: Screensaver, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if x.fermo not in ("orologio", "resta", "prima", "gira") or x.saver not in SCREENSAVER or x.foto_ogni not in FOTO_OGNI:
        raise HTTPException(400, "scelta non valida")
    if not all(re.fullmatch("([01][0-9]|2[0-3]):[0-5][0-9]", o) for o in (x.dalle, x.alle)):
        raise HTTPException(400, "controlla gli orari")
    if len(x.sensori) > 12:
        raise HTTPException(400, "Al massimo 12 sensori")
    if x.stanze is not None and len(x.stanze) > STANZE_SALVASCHERMO:
        raise HTTPException(400, f"Al massimo {STANZE_SALVASCHERMO} stanze")
    for scelta in (x.tocco or {}).values():
        if scelta.azione not in AZIONI_TOCCO or scelta.minuti not in MINUTI_TOCCO or not 5 <= scelta.gradi <= 30:
            raise HTTPException(400, "scelta non valida")
    with blocco:
        stanze = conf_schermo()["stanze"] if x.stanze is None else list(dict.fromkeys(x.stanze))
        tocco = dict(conf_schermo()["tocco"])
        for ident, scelta in (x.tocco or {}).items():
            prima = (tocco.get(ident) or {}).get("scenario")
            trovato = next((s for s in scenari_tuya if s["id"] == scelta.scenario), None)
            scenario = {"id": trovato["id"], "casa": trovato["casa"], "nome": trovato["nome"]} if trovato \
                else prima if prima and prima["id"] == scelta.scenario else None
            tocco[ident] = {"azione": scelta.azione, "gradi": round(scelta.gradi * 2) / 2, "minuti": scelta.minuti, "scenario": scenario}
        sensori = [k for k in dict.fromkeys(x.sensori) if k in dispositivi]
        nomi = conf_schermo()["nomi"] if x.nomi is None else {
            k: " ".join(v.split())[:30] for k, v in x.nomi.items() if k in dispositivi and v.strip()}
    FILE_SCHERMO.write_text(json.dumps(dict(conf_schermo(), orologio=True, fermo=x.fermo, secondi=min(900, max(10, x.secondi)),
                                            saver=x.saver, sensori=sensori, nomi=nomi, foto_ogni=x.foto_ogni, foto_ora=x.foto_ora,
                                            foto_temp=x.foto_temp, notte=x.notte, dalle=x.dalle, alle=x.alle,
                                            stanze=stanze, tocco=tocco)), encoding="utf-8")
    return {"ok": True}


@app.post("/api/foto")
async def api_carica_foto(richiesta: Request, x_casa: str = Header(default="")):
    """Una foto alla volta, gia rimpicciolita in JPEG dal telefono o dal computer."""
    controlla_origine(x_casa)
    if len(elenco_foto()) >= FOTO_MASSIME:
        raise HTTPException(400, f"Ci sono gia {FOTO_MASSIME} foto: eliminane qualcuna")
    dati = bytearray()
    async for pezzo in richiesta.stream():
        dati += pezzo
        if len(dati) > FOTO_PESO:
            raise HTTPException(413, "Foto troppo grande")
    if not dati.startswith(bytes((0xFF, 0xD8, 0xFF))):
        raise HTTPException(400, "Non e una foto JPEG")
    CARTELLA_FOTO.mkdir(exist_ok=True)
    nome = secrets.token_hex(8) + ".jpg"
    (CARTELLA_FOTO / nome).write_bytes(dati)
    return {"nome": nome}


@app.post("/api/foto/elimina")
def api_elimina_foto(x: UnaFoto, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if not NOME_FOTO.fullmatch(x.nome):
        raise HTTPException(400, "nome non valido")
    (CARTELLA_FOTO / x.nome).unlink(missing_ok=True)
    return {"ok": True}


@app.get("/api/foto/{nome}")
def api_foto(nome: str):
    if not NOME_FOTO.fullmatch(nome) or not (CARTELLA_FOTO / nome).is_file():
        raise HTTPException(404, "foto non trovata")
    return FileResponse(CARTELLA_FOTO / nome, media_type="image/jpeg")


def conf_app(conf, richiesta):
    """Sull'app non contano le scelte fatte per il monitor collegato alla Raspberry: sempre acceso, tutte le schede."""
    conf = dict(conf, attivo=True, sezioni=list(conf["ordine"]), grandezza="auto", scorri="animato", mouse=True)
    if "RaptorSaver" in richiesta.headers.get("user-agent", ""):
        conf["fermo"] = "orologio"
    else:
        conf.update(fermo="", notte=False)
    return conf


@app.get("/api/schermo")
def api_schermo(richiesta: Request, l: int = 0, a: int = 0, t: int = 0):
    """Quello che il monitor deve sapere di continuo."""
    conf, adesso = conf_schermo(), datetime.datetime.now()
    if da_app(richiesta):
        conf = conf_app(conf, richiesta)
    elif (dallo_schermo(richiesta) or di_schermo(richiesta)) and l:
        schermo_visto.update(quando=time.time(), l=l, a=a)
        if t:          # il monitor ha ricevuto un tocco vero (non un mouse)
            schermo_visto["tocco"] = True
    with allarme_blocco:
        fase = leggi_allarme()["stato"]["fase"]
    saver = conf["saver"] if conf["fermo"] == "orologio" else ""
    return {"conf": conf, "versione": VERSIONE, "notte": di_notte(conf, adesso), "urgente": fase in ("entrata", "allarme"),
            "tema": tema_monitor(conf), "colonne": colonne_monitor(conf), "termo": aspetto()["termo"],
            "foto": elenco_foto() if saver == "foto" else [],
            "temperature": temperature_scelte(conf) if saver == "temperature" or saver == "foto" and conf["foto_temp"] else [],
            "stanze": stanze_monitor(conf) if saver == "termostati" else []}


def monitor_collegato():
    """True o False; None se il sistema non lo sa dire."""
    stati_prese = [file_sistema(str(p)) for p in Path("/sys/class/drm").glob("*HDMI*/status")]
    return any(x.strip() == "connected" for x in stati_prese) if stati_prese else None


def monitor_dsi():
    return any(file_sistema(str(p)).strip() == "connected" for p in Path("/sys/class/drm").glob("*DSI*/status"))


NOMI_TOCCO_DSI = ("goodix", "ft5x06")          # i circuiti del tocco dei monitor DSI


def touch_collegato(cartella="/sys/class/input", dsi=False):
    """Un dispositivo che si tocca direttamente sullo schermo (proprieta "direct" di Linux, o "touch" nel nome).
    Quello del monitor DSI si conta a parte da quelli USB dei monitor HDMI."""
    for d in Path(cartella).glob("event*/device"):
        nome = file_sistema(str(d / "name")).lower()
        if any(x in nome for x in NOMI_TOCCO_DSI) != dsi:
            continue
        if dsi or "touch" in nome:
            return True
        try:
            if int(file_sistema(str(d / "properties")).split()[-1], 16) & 2:
                return True
        except (ValueError, IndexError):
            pass
    return False


@app.get("/api/schermo/impostazioni")
def api_schermo_impostazioni():
    vivo = time.time() - schermo_visto["quando"] < 20
    with allarme_blocco:
        ha_pin = bool(leggi_allarme()["pin"])
    return {"conf": conf_schermo(), "monitor": monitor_collegato(), "touch": touch_collegato(), "ha_pin": ha_pin,
            "installato": SERVIZIO_SCHERMO.exists(), "aggiornato": servizio_aggiornato(), "vivo": vivo,
            "toccato": bool(schermo_visto.get("tocco")),
            "risoluzione": f"{schermo_visto['l']}×{schermo_visto['a']}" if vivo else "",
            "comando": f"sudo python3 {shlex.quote(str(PROGRAMMA))} --installa-schermo",
            "dsi": {"monitor": monitor_dsi(), "touch": touch_collegato(dsi=True), "preparato": dsi_preparato(),
                    "comando": f"sudo python3 {shlex.quote(str(PROGRAMMA))} --installa-schermo --dsi"}}


class ConfSchermo(BaseModel):
    attivo: bool
    sezioni: list[str]
    ordine: list[str] | None = None    # in che ordine stanno i tasti sul monitor; se manca resta com'e
    fermo: str | None = None           # fermo, secondi e notte si scelgono in Aspetto e screensaver: se mancano restano
    secondi: int | None = None
    grandezza: str = "auto"
    mouse: bool = True
    senza_pin: bool | None = None      # si sceglie nelle impostazioni dell'allarme: se manca resta com'e
    notte: bool | None = None
    dalle: str | None = None
    alle: str | None = None
    uscita: str = ""                   # "hdmi" o "dsi": di quale sono le scelte; vuoto = quella in uso
    scorri: str | None = None
    verso: str | None = None           # solo per il DSI
    capovolto: bool | None = None
    luce: int | None = None


class ConfAudio(BaseModel):
    suono: bool
    click: int
    volume: int
    audio: str


@app.get("/api/audio")
def api_audio():
    conf = conf_schermo()
    return {**{k: conf[k] for k in ("suono", "click", "volume", "audio")},
            "jack": bool(scheda_audio("jack")), "hdmi": bool(scheda_audio("hdmi")), "installato": SERVIZIO_SCHERMO.exists()}


@app.post("/api/audio")
def api_salva_audio(x: ConfAudio, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if not 1 <= x.click <= 10 or not 0 <= x.volume <= 100 or x.audio not in SCHEDE_AUDIO:
        raise HTTPException(400, "scelta non valida")
    with blocco:
        prima = conf_schermo()
        FILE_SCHERMO.write_text(json.dumps(dict(prima, orologio=True, suono=x.suono, click=x.click, volume=x.volume,
                                                audio=x.audio)), encoding="utf-8")
    if x.audio != prima["audio"]:          # la presa si decide all'avvio dello schermo
        threading.Timer(2, riavvia_schermo).start()
    return {"ok": True, "riavvio": x.audio != prima["audio"]}


class TemaMonitor(BaseModel):
    tema: str


@app.post("/api/schermo/tema")
def api_schermo_tema(x: TemaMonitor, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if x.tema not in SCELTE_ASPETTO["tema"]:
        raise HTTPException(400, "scelta non valida")
    FILE_SCHERMO.write_text(json.dumps(dict(conf_schermo(), orologio=True, tema=x.tema)), encoding="utf-8")
    return {"ok": True}


class ColonneMonitor(BaseModel):
    colonne: str


@app.post("/api/schermo/colonne")
def api_schermo_colonne(x: ColonneMonitor, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if x.colonne not in SCELTE_ASPETTO["colonne"]:
        raise HTTPException(400, "scelta non valida")
    with blocco:
        FILE_SCHERMO.write_text(json.dumps(dict(conf_schermo(), orologio=True, colonne=x.colonne)), encoding="utf-8")
    return {"ok": True}


class GraficoMonitor(BaseModel):
    grafico: str


@app.post("/api/schermo/grafico")
def api_schermo_grafico(x: GraficoMonitor, x_casa: str = Header(default="")):
    """Il monitor non ha password: si ricorda qui lo stile del grafico dei consumi scelto col dito."""
    controlla_origine(x_casa)
    if x.grafico not in SCELTE_ASPETTO["grafico"]:
        raise HTTPException(400, "scelta non valida")
    with blocco:
        FILE_SCHERMO.write_text(json.dumps(dict(conf_schermo(), orologio=True, grafico=x.grafico)), encoding="utf-8")
    return {"ok": True}


class SenzaPin(BaseModel):
    senza_pin: bool


@app.post("/api/schermo/senza-pin")
def api_schermo_senza_pin(x: SenzaPin, x_casa: str = Header(default="")):
    """Se non c'e un PIN: il monitor puo disinserire lo stesso? Si sceglie dalle impostazioni dell'allarme."""
    controlla_origine(x_casa)
    FILE_SCHERMO.write_text(json.dumps(dict(conf_schermo(), orologio=True, senza_pin=x.senza_pin)), encoding="utf-8")
    return {"ok": True}


@app.post("/api/schermo/impostazioni")
def api_salva_schermo(c: ConfSchermo, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    prima = conf_schermo()
    quale = c.uscita or prima["uscita"]
    if quale not in USCITE_BASE:
        raise HTTPException(400, "scelta non valida")
    u = dict(prima["uscite"][quale])
    ordine = [s for s in dict.fromkeys(u["ordine"] if c.ordine is None else c.ordine) if s in PAGINE_MONITOR]
    ordine += [s for s in PAGINE_MONITOR if s not in ordine]
    sezioni = [s for s in ordine if s in c.sezioni]
    for voce in ("fermo", "secondi", "notte", "dalle", "alle"):
        if getattr(c, voce) is None:
            setattr(c, voce, prima[voce])
    if c.fermo not in ("orologio", "resta", "prima", "gira") or c.grandezza not in GRANDEZZE_SCHERMO:
        raise HTTPException(400, "scelta non valida")
    if not sezioni:
        raise HTTPException(400, "Scegli almeno una cosa da mostrare")
    if not all(re.fullmatch("([01][0-9]|2[0-3]):[0-5][0-9]", x) for x in (c.dalle, c.alle)):
        raise HTTPException(400, "controlla gli orari")
    u.update(sezioni=sezioni, ordine=ordine, grandezza=c.grandezza, mouse=c.mouse)
    if c.scorri is not None:
        if c.scorri not in SCORRIMENTI:
            raise HTTPException(400, "scelta non valida")
        u["scorri"] = c.scorri
    if quale == "dsi":
        if c.verso not in (None, "verticale", "orizzontale") or c.luce is not None and not 10 <= c.luce <= 100:
            raise HTTPException(400, "scelta non valida")
        u.update({k: v for k, v in (("verso", c.verso), ("capovolto", c.capovolto), ("luce", c.luce)) if v is not None})
    uscite = dict(prima["uscite"], **{quale: u})
    if c.attivo:                       # si usa un monitor alla volta
        uscita, attivo = quale, True
    elif quale == prima["uscita"]:
        uscita, attivo = quale, False
    else:
        uscita, attivo = prima["uscita"], prima["attivo"]
    nuovo = dict(prima, orologio=True, attivo=attivo, uscita=uscita, uscite=uscite, fermo=c.fermo,
                 secondi=min(900, max(10, c.secondi)), senza_pin=prima["senza_pin"] if c.senza_pin is None else c.senza_pin,
                 notte=c.notte, dalle=c.dalle, alle=c.alle, **{k: uscite[uscita][k] for k in PER_USCITA})
    FILE_SCHERMO.write_text(json.dumps(nuovo), encoding="utf-8")
    if uscita == "dsi":
        imposta_luce(uscite["dsi"]["luce"])
    riavvio = avvio_schermo(nuovo) != avvio_schermo(prima)
    if riavvio:                        # prima si risponde a chi ha salvato
        threading.Timer(2, riavvia_schermo).start()
    return {"ok": True, "riavvio": riavvio}


# il carattere del tema scuro del monitor: Manrope (c) 2018 The Manrope Project Authors, licenza SIL Open Font License 1.1
CARATTERE_MONITOR = """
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
WP7oEeL/AQA=
""".replace("\n", "")

# quello che si vede e si tocca solo sul monitor (si aggiunge in coda alla pagina del pannello)
# ---------------------------------------------------------------- suoni dei tasti: dieci click disegnati dal browser, senza file
CLICK_JS = r"""
window.raptorClick = window.raptorClick || (()=>{
  const tono = (c,out,t,o) => {
    const s = c.createOscillator(), g = c.createGain();
    s.type = o.forma || "sine";
    s.frequency.setValueAtTime(o.f, t);
    if(o.fine) s.frequency.exponentialRampToValueAtTime(o.fine, t+o.durata);
    g.gain.setValueAtTime(0.0001, t);
    g.gain.exponentialRampToValueAtTime(o.v, t+(o.attacco||0.002));
    g.gain.exponentialRampToValueAtTime(0.0001, t+o.durata);
    s.connect(g).connect(out); s.start(t); s.stop(t+o.durata+0.01);
  };
  const fruscio = (c,out,t,o) => {
    const n = Math.ceil(c.sampleRate*o.durata), b = c.createBuffer(1,n,c.sampleRate), d = b.getChannelData(0);
    let seme = 7;
    for(let i=0;i<n;i++){seme = (seme*16807)%2147483647; d[i] = (seme/1073741824-1)*Math.pow(1-i/n,3)}
    const s = c.createBufferSource(), f = c.createBiquadFilter(), g = c.createGain();
    s.buffer = b; f.type = o.filtro; f.frequency.value = o.f; f.Q.value = o.q||1; g.gain.value = o.v;
    s.connect(f).connect(g).connect(out); s.start(t);
  };
  const SUONI = [
    ["Tic secco", (c,o,t)=>fruscio(c,o,t,{durata:.018, filtro:"highpass", f:2500, v:.85})],
    ["Toc di legno", (c,o,t)=>{tono(c,o,t,{f:820, fine:520, durata:.06, v:.7, forma:"triangle"}); fruscio(c,o,t,{durata:.012, filtro:"bandpass", f:1600, v:.6})}],
    ["Goccia", (c,o,t)=>tono(c,o,t,{f:520, fine:1350, durata:.09, v:.55, attacco:.006})],
    ["Morbido", (c,o,t)=>tono(c,o,t,{f:430, fine:300, durata:.08, v:.7, attacco:.008})],
    ["Tastiera", (c,o,t)=>{fruscio(c,o,t,{durata:.025, filtro:"bandpass", f:3200, q:1.5, v:1.3}); fruscio(c,o,t+.045,{durata:.02, filtro:"bandpass", f:1900, q:1.5, v:.7})}],
    ["Bip corto", (c,o,t)=>tono(c,o,t,{f:1500, durata:.055, v:.28, forma:"square"})],
    ["Cristallo", (c,o,t)=>{tono(c,o,t,{f:2093, durata:.16, v:.35}); tono(c,o,t,{f:3136, durata:.11, v:.2})}],
    ["Pop", (c,o,t)=>tono(c,o,t,{f:240, fine:760, durata:.05, v:.8})],
    ["Doppio tic", (c,o,t)=>{tono(c,o,t,{f:1800, durata:.02, v:.4, forma:"triangle"}); tono(c,o,t+.055,{f:2400, durata:.02, v:.4, forma:"triangle"})}],
    ["Colpetto basso", (c,o,t)=>{tono(c,o,t,{f:170, fine:90, durata:.07, v:.9}); fruscio(c,o,t,{durata:.01, filtro:"lowpass", f:900, v:.8})}]
  ];
  let ctx = null;
  const suona = (n, volume) => {          // n da 1 a 10, volume da 0 a 100
    try{
      ctx = ctx || new AudioContext({latencyHint:"interactive"});
      if(ctx.state==="suspended") ctx.resume();
      const g = ctx.createGain(); g.gain.value = volume/100; g.connect(ctx.destination);
      SUONI[n-1][1](ctx, g, ctx.currentTime+0.005);
      api.suonati++;
    }catch(e){}
  };
  const api = {nomi: SUONI.map(x=>x[0]), suona, suonati: 0,
    TASTI: "button,a[href],label,select,input[type=checkbox],input[type=radio],input[type=range],[role=button],[role=switch],[role=slider]"};
  // sul monitor suona un tasto premuto davvero (non uno sfiorato scorrendo); "scelta" dice se e con che click
  api.tic = () => {};
  api.muta = () => false;            // vero quando un tocco non deve contare (si e appena usciti dallo screensaver)
  api.ascolta = scelta => {
    let giu = null, ultimo = 0;
    api.tic = () => {const c = scelta(); if(c && c.suono) suona(c.click, c.volume)};
    const premuto = e => {
      const t = e.isTrusted && e.target instanceof Element && e.target.closest(api.TASTI);
      if(!t || api.muta() || t.closest("[role=slider]")) return;          // la manopola suona solo quando il pallino si muove
      if(e.type==="click" && giu && e.detail && Math.hypot(e.clientX-giu[0], e.clientY-giu[1])>12) return;
      if(Date.now()-ultimo<80) return;
      ultimo = Date.now(); api.tic();
    };
    addEventListener("pointerdown", e=>{giu = [e.clientX, e.clientY]}, {capture:true, passive:true});
    addEventListener("click", premuto, {capture:true, passive:true});
    addEventListener("change", e=>{if(e.target instanceof Element && e.target.matches("input[type=range],select")) premuto(e)}, {capture:true, passive:true});
  };
  return api;
})();
"""


SCHERMO_EXTRA = r"""<style>
 /* sul monitor si scorre con il dito: nessuna barra di scorrimento, neppure sopra il salvaschermo */
 html[data-tocco],html[data-tocco] *{scrollbar-width:none}
 html[data-tocco].topo,html[data-tocco].topo *{cursor:default!important} html[data-tocco].topo button{cursor:pointer!important}
 html[data-tocco],html[data-tocco] *{cursor:none!important;-webkit-user-select:none;user-select:none;-webkit-tap-highlight-color:transparent}
 html[data-tocco] #app{display:block} html[data-tocco] nav,html[data-tocco] #ver,html[data-tocco] #conta,html[data-tocco] header .azioni{display:none!important}
 html[data-tocco] main{padding:10px 14px 104px}
 html[data-tocco] header{padding-bottom:8px;flex-wrap:nowrap} html[data-tocco] #adesso{display:block!important;text-align:right}
 /* configurazioni: restano su telefono e computer */
 html[data-tocco] #barra-stanze,html[data-tocco] #vista .impianto,html[data-tocco] .btn.associa,
 html[data-tocco] .al-apri,html[data-tocco] #al-impostazioni,
 html[data-tocco] .al-ordina,html[data-tocco] .en-matita,html[data-tocco] #en-file,html[data-tocco] #en-costo{display:none!important}
 html[data-tocco] .btn{min-height:52px;min-width:52px}
 html[data-tocco] .modi .btn{flex:1}
 html[data-tocco] .gg{min-height:48px;font-size:15px}
 html[data-tocco] .modulo.gg-campi{display:flex;flex-wrap:wrap;gap:14px;max-width:none;align-items:flex-end} html[data-tocco] .gg-campi>.btn{margin-left:auto}
 html[data-tocco] input.ora-tocco{width:110px;text-align:center;font-size:22px;font-weight:800;padding:9px}
 .passi small{display:block;font-size:11px;font-weight:800;color:var(--muto2);text-transform:uppercase} .passi>div{display:flex;align-items:center;gap:8px;margin-top:6px}
 html[data-tocco] .passi .gg{width:56px;font-size:28px;flex:none;color:var(--testo)} html[data-tocco] .passi input{width:88px;margin:0;text-align:center;font-size:22px;font-weight:800;padding:9px}
 .scelta-ora small{display:block;margin:8px 0 4px;font-weight:800;color:var(--muto2);text-transform:uppercase;font-size:11px}
 .ora-scelta{text-align:center;font-size:34px;font-weight:800;font-variant-numeric:tabular-nums}
 .ore-tocco{display:grid;grid-template-columns:repeat(8,1fr);gap:6px} .min-tocco{display:grid;grid-template-columns:repeat(6,1fr);gap:6px}
 html[data-tocco] .scelta-ora .gg{min-height:44px;padding:0;color:var(--testo)} html[data-tocco] .scelta-ora .gg.on{color:#181a20}
 html[data-tocco] dialog:has(.scelta-ora){width:min(560px,94vw);padding:14px 18px} html.basso dialog:has(.scelta-ora) p{display:none}
 html.bassissimo dialog:has(.scelta-ora){padding:8px 14px} html.bassissimo[data-tocco] .scelta-ora .gg{min-height:40px} html.bassissimo .ora-scelta{font-size:24px;line-height:1.1}
 html.bassissimo .scelta-ora small{margin:2px 0} html.bassissimo dialog:has(.scelta-ora) h3{margin:0;font-size:15px} html.bassissimo dialog:has(.scelta-ora) .azioni{margin-top:8px}
 html[data-tocco] .seg button{min-height:52px;padding:0 18px} html[data-tocco] .barra .btn.gelo{min-height:52px}
 #barra-tocco{position:fixed;left:0;right:0;bottom:0;display:flex;gap:10px;padding:10px 14px;background:var(--card);border-top:1px solid var(--linea);z-index:20}
 #barra-tocco button{flex:1;display:flex;align-items:center;justify-content:center;gap:10px;min-height:68px;border-radius:14px;border:2px solid var(--linea);background:var(--fondo);color:var(--testo);font:800 19px Inter,"Segoe UI",system-ui,sans-serif}
 #barra-tocco button.att{border-color:var(--accento);color:var(--accento)}
 #barra-tocco.tante{gap:6px;padding-left:8px;padding-right:8px} #barra-tocco.tante button{gap:7px;font-size:17px;min-width:0;padding:0 4px}
 /* luci e prese: si accendono e si regolano, il resto si fa da telefono o computer */
 html[data-tocco] #vista .maniglia,html[data-tocco] #vista .comandi-scheda,html[data-tocco][data-scheda="luci"] #vista>.azioni,html[data-tocco][data-scheda="prese"] #vista>.azioni{display:none!important}
 html[data-tocco][data-tema="scuro"] .c.acceso .stato-d.si{background:#17150e;color:#7ff0bd}
 #riposo{position:fixed;inset:0;z-index:90;background:#0b0d10;color:#8e949d;display:flex;flex-direction:column;align-items:center;justify-content:center;font-family:Inter,"Segoe UI",system-ui,sans-serif}
 #riposo div{display:flex;flex-direction:column;align-items:center} #riposo b{font-weight:300;line-height:1;font-variant-numeric:tabular-nums;color:#a3a9b2} #riposo span{text-transform:capitalize;letter-spacing:1px}
 #riposo.nero{background:#000}
 #riposo .come{position:absolute;left:50%;top:22px;transform:translateX(-50%);z-index:3;margin:0;width:max-content;max-width:92vw;padding:10px 20px;border-radius:999px;background:#1d2943;color:#eef3fd;font-size:16px;font-weight:700;text-align:center}
 #riposo .tenuto{position:absolute;z-index:4;width:130px;height:130px;margin:-65px 0 0 -65px;pointer-events:none}
 #riposo .tenuto svg{width:100%;height:100%;transform:rotate(-90deg)} #riposo .tenuto circle{fill:none;stroke:rgba(150,175,235,.22);stroke-width:7}
 #riposo .tenuto .pieno{stroke:#ffc857;stroke-linecap:round;stroke-dasharray:277;stroke-dashoffset:277;animation:tieni 1.5s linear forwards}
 @keyframes tieni{to{stroke-dashoffset:0}}
 #riposo .come[hidden],#riposo .tenuto[hidden]{display:none}
#riposo .rilascio{position:absolute;left:0;right:0;bottom:max(3px,calc(var(--u,1px)*6));z-index:2;margin:0;text-align:center;font-size:max(13px,calc(var(--u,1px)*18));font-weight:600;color:#8e99b0;text-shadow:0 1px 3px #000;pointer-events:none}
 /* zone fisse: niente si sposta o cambia misura quando cambiano l'ora o una temperatura */
 #riposo>div.quadrante{position:absolute;inset:0;pointer-events:none}
 #riposo .zona-ora{position:absolute;left:0;right:0;top:0;bottom:0;justify-content:center;white-space:nowrap}
 #riposo.con-gradi .zona-ora{bottom:42%} #riposo.tanti .zona-ora{bottom:55%}
 #riposo .termo{position:absolute;left:3%;right:3%;top:58%;bottom:0;flex-direction:row;flex-wrap:wrap;justify-content:center;align-items:flex-start;align-content:flex-start;gap:.7em;text-align:center}
 #riposo.tanti .termo{top:45%}
 #riposo .termo>div{width:10.5em;height:6.8em;justify-content:center;padding:.6em .5em;border:1px solid #333b47;border-radius:.9em;background:#141820}
 #riposo .termo em{font-style:normal;font-size:2em;font-weight:300;line-height:1.15;color:#c3c9d2;font-variant-numeric:tabular-nums}
 #riposo .termo small{font-size:.95em;line-height:1.2;max-width:100%;overflow-wrap:anywhere} #riposo .termo i{font-style:normal;font-size:.7em;line-height:1.2;max-width:100%;overflow-wrap:anywhere;opacity:.7}
 #riposo img{position:absolute;inset:0;width:100%;height:100%;object-fit:contain;background:#000}
 #riposo.con-foto>div.quadrante{color:#fff;text-shadow:0 1px 3px #000,0 0 14px #000}
 #riposo.con-foto .zona-ora{right:auto;top:auto;bottom:5%;left:3%;align-items:flex-start}
 #riposo.con-foto b,#riposo.con-foto .termo em{color:#fff} #riposo.con-foto .termo{top:4%;bottom:auto;justify-content:flex-end}
 #riposo.con-foto .termo>div{width:9em;background:rgba(0,0,0,.55);border-color:rgba(255,255,255,.3)}
 /* orologio e termostati: l'ora grande, le stanze tutte in basso su una riga, senza cornici.
    --u e un punto del disegno su 1920x1080 */
 #riposo.casa{background:#070a12;font-family:"Casa Monitor",Inter,"Segoe UI",system-ui,sans-serif;font-variant-numeric:tabular-nums}
 #riposo.casa .zona-ora{bottom:calc(var(--u)*335)} #riposo.casa b{font-weight:200;color:#c2cbdf;letter-spacing:calc(var(--u)*-10);line-height:.95}
 #riposo.casa .zona-ora span{color:#8a96b3;font-weight:300;text-transform:none;display:block} #riposo.casa .zona-ora span::first-letter{text-transform:uppercase}
 #riposo .stanze{position:absolute;left:calc(var(--u)*70);right:calc(var(--u)*70);bottom:calc(var(--u)*30);height:calc(var(--u)*290);display:flex;flex-direction:row;align-items:stretch;gap:calc(var(--u)*40)}
 #riposo .stanze[hidden]{display:none}
 #riposo .stanze button{flex:1 1 0;min-width:0;min-height:0;margin:0;padding:calc(var(--u)*24) calc(var(--u)*8) 0;border:0;border-top:calc(var(--u)*6) solid #212b47;border-radius:0;box-shadow:none;background:transparent;color:#b7c1da;font:inherit;display:flex;flex-direction:column;align-items:center;gap:calc(var(--u)*6)}
 #riposo .stanze button.si{border-top-color:#e07a1c;background:linear-gradient(180deg,rgba(158,74,14,.85),rgba(100,42,6,.25));color:#fff1e3}
 #riposo .stanze span{text-transform:none;letter-spacing:0;line-height:1.2}
 #riposo .stanze .capo{display:flex;align-items:center;justify-content:center;gap:calc(var(--u)*12);max-width:100%}
 #riposo .stanze .nome{font-size:calc(var(--u)*34);font-weight:500;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
 #riposo .stanze .gradi{font-size:calc(var(--u)*96);font-weight:200;line-height:1.05}
 #riposo .stanze .um{font-size:calc(var(--u)*27);font-weight:500;color:#8591b0;height:1.3em} #riposo .stanze button.si .um{color:#ffd9b5}
 #riposo .stanze .resta{font-size:calc(var(--u)*40);font-weight:600;color:#ffd9b5;height:1.2em}
#riposo .stanze svg{flex:none;width:calc(var(--u)*28);height:calc(var(--u)*35)}
 #riposo .stanze svg .fuori{fill:none;stroke:#4a577c;stroke-width:2} #riposo .stanze svg .dentro{fill:none}
 #riposo .stanze .accesa svg .fuori{fill:#ffa03c;stroke:none} #riposo .stanze .accesa svg .dentro{fill:#ffd66b}
 #riposo .stanze.tante{gap:calc(var(--u)*22)} #riposo .stanze.tante .nome{font-size:calc(var(--u)*28)}
 #riposo .stanze.tante .gradi{font-size:calc(var(--u)*80)} #riposo .stanze.tante .um{font-size:calc(var(--u)*23)} #riposo .stanze.tante .resta{font-size:calc(var(--u)*35)}
 #riposo .detto{position:absolute;left:50%;bottom:calc(var(--u)*340);transform:translateX(-50%);margin:0;max-width:90%;padding:calc(var(--u)*14) calc(var(--u)*30);border-radius:999px;background:#1d2946;color:#eef3fd;font-size:calc(var(--u)*30);font-weight:700;white-space:nowrap}
 #riposo .detto[hidden]{display:none}
 #rotella{position:fixed;top:8px;right:10px;z-index:25;width:58px;height:58px;display:flex;align-items:center;justify-content:center;border-radius:14px;border:2px solid var(--linea);background:var(--card);color:var(--testo);padding:0}
 html[data-tocco] header{padding-right:76px}
 html,body{overscroll-behavior-x:none}      /* scorrendo di lato non si torna alla pagina di prima */
 html.basso #rotella{width:50px;height:40px;top:2px;border-radius:11px} html.basso #rotella svg{width:26px;height:26px}
 /* lo scorrimento fra le schede: la pagina segue il dito, la vicina entra di fianco */
 html[data-tocco] body{touch-action:pan-y} html[data-tocco] #app{overflow-x:clip}
 .vicina{position:fixed;left:0;right:0;z-index:15;overflow:hidden;pointer-events:none}
 html .vicina>main{padding-top:0!important}
 .vicina-nome{text-align:center;padding-top:18vh;font-size:34px;font-weight:800;color:var(--muto)}
 /* ---------- tema scuro del monitor: una plancia di casa di notte. Blu profondo, riquadri in rilievo,
    e si illumina solo cio che e acceso o scelto: l'arco col colore della temperatura, l'allarme, la scheda */
 @font-face{font-family:"Casa Monitor";src:url(data:font/woff2;base64,__CARATTERE__) format("woff2");font-weight:200 800}
 html[data-tocco][data-tema="scuro"]{--fondo:#0b111f;--testo:#eef3fd;--testo2:#cdd6ea;--muto:#8e9cbc;--muto2:#a8b5d2;--accento:#ffc857;--scelto:#2d2713;--card:#182238;--card2:#1d2943;--tess:#1b2641;--tess-ko:#151c2e;--campo:#0f1628;--btn:#25314f;--bordo-btn:#31416a;--bordo-card:#273453;--linea:#222d48;--pallino:#27344f;--spento:#3c4a6c;--verde:#45d995;--rosso:#ff7184;--rilievo:inset 0 1px 0 rgba(255,255,255,.06),0 18px 34px -22px rgba(0,0,0,.9);--lastra:linear-gradient(180deg,#1d2946 0%,#161f35 100%);background:#0a0f1c}
 :where([data-tocco][data-tema="scuro"]) body{background:transparent;font-family:"Casa Monitor",Inter,"Segoe UI",system-ui,sans-serif;font-variant-numeric:tabular-nums;line-height:1.2}
 :where([data-tocco][data-tema="scuro"]) body::before{content:"";position:fixed;inset:0;z-index:-1;background:radial-gradient(130% 95% at 50% -15%,#26396a 0%,#152039 42%,#0a0f1c 100%)}
 :where([data-tocco][data-tema="scuro"]) header{border-bottom-color:transparent}
 :where([data-tocco][data-tema="scuro"]) h1{font-weight:800;letter-spacing:2.5px;color:var(--muto2)}
 :where([data-tocco][data-tema="scuro"]) #adesso b{font-weight:300;font-size:34px;line-height:1}
 :where([data-tocco][data-tema="scuro"]) .riquadro,:where([data-tocco][data-tema="scuro"]) .zona,:where([data-tocco][data-tema="scuro"]) .en-pinza{background:var(--lastra);border:1px solid rgba(150,175,235,.12);box-shadow:var(--rilievo);border-radius:22px}
 :where([data-tocco][data-tema="scuro"]) .btn{border-color:transparent;border-radius:14px;box-shadow:inset 0 1px 0 rgba(255,255,255,.07)}
 :where([data-tocco][data-tema="scuro"]) .btn.giallo,:where([data-tocco][data-tema="scuro"]) .seg button.si,:where([data-tocco][data-tema="scuro"]) .gg.on{background:linear-gradient(180deg,#ffd784,#f6b53d);border-color:transparent;color:#231903;box-shadow:0 9px 22px -11px rgba(255,190,70,.8)}
 :where([data-tocco][data-tema="scuro"]) .seg{background:#0f1628;border-color:rgba(150,175,235,.1);border-radius:14px;padding:1px} :where([data-tocco][data-tema="scuro"]) .seg button{border-radius:12px}
 :where([data-tocco][data-tema="scuro"]) .gg{border-color:transparent;background:#222d4b;border-radius:12px;color:var(--testo)}
 :where([data-tocco][data-tema="scuro"]) .stato-d.si{background:rgba(69,217,149,.16);color:#73efb6} :where([data-tocco][data-tema="scuro"]) .stato-d.no{background:rgba(150,170,220,.15);color:#bcc8e4}
 :where([data-tocco][data-tema="scuro"]) .stato-d.ko{background:rgba(255,113,132,.18);color:#ff9dab} :where([data-tocco][data-tema="scuro"]) .stato-d.allerta{background:rgba(255,190,70,.18);color:#ffd480}
 /* termostato: la luce della stanza segue la temperatura scelta */
 :where([data-tocco][data-tema="scuro"]) .manopola{background:radial-gradient(closest-side at 50% 54%,color-mix(in srgb,var(--tinta,#5aa9ff) 22%,transparent) 0%,color-mix(in srgb,var(--tinta,#5aa9ff) 9%,transparent) 62%,transparent 100%)}
 :where([data-tocco][data-tema="scuro"]) .manopola .binario{stroke:#232f4e}
 :where([data-tocco][data-tema="scuro"]) .manopola .pieno{filter:drop-shadow(0 0 7px color-mix(in srgb,var(--tinta,#5aa9ff) 70%,transparent))}
 :where([data-tocco][data-tema="scuro"]) .manopola .pomello{filter:drop-shadow(0 2px 5px rgba(0,0,0,.6))}
 :where([data-tocco][data-tema="scuro"]) .manopola .voluta{font-weight:300;font-size:68px;letter-spacing:-1px}
 :where([data-tocco][data-tema="scuro"]) .manopola .piccolo,:where([data-tocco][data-tema="scuro"]) .manopola .attuale,:where([data-tocco][data-tema="scuro"]) .manopola .umido{font-weight:600}
 :where([data-tocco][data-tema="scuro"]) .frecce .btn{border-radius:50%;background:linear-gradient(180deg,#2c3a5e,#212c4a);box-shadow:inset 0 1px 0 rgba(255,255,255,.1),0 12px 20px -13px #000;font-weight:500}
 :where([data-tocco][data-tema="scuro"]) .zona.centrale{background:linear-gradient(180deg,color-mix(in srgb,#ffc857 15%,#1d2946),#161f35);border:1px solid rgba(255,200,87,.45)}
 :where([data-tocco][data-tema="scuro"]) .zona.scalda{border-color:rgba(255,150,60,.65);box-shadow:0 0 0 1px rgba(255,150,60,.3),0 0 34px -10px rgba(255,140,50,.6)}
 /* energia */
 :where([data-tocco][data-tema="scuro"]) .en-pinza.cons{border-left:4px solid var(--rosso);background:radial-gradient(80% 90% at 0% 0%,rgba(255,113,132,.17),transparent 70%),var(--lastra)}
 :where([data-tocco][data-tema="scuro"]) .en-pinza.fv{border-left:4px solid var(--verde);background:radial-gradient(80% 90% at 0% 0%,rgba(69,217,149,.17),transparent 70%),var(--lastra)}
 :where([data-tocco][data-tema="scuro"]) .en-watt{font-weight:300;font-size:46px}
 :where([data-tocco][data-tema="scuro"]) .en-num{border-width:1px;border-radius:16px}
 :where([data-tocco][data-tema="scuro"]) .en-griglia{stroke-opacity:.12}
 /* allarme */
 :where([data-tocco][data-tema="scuro"]) .all-stato{background:radial-gradient(48% 80% at 50% 32%,color-mix(in srgb,var(--al,#45d995) 20%,transparent),transparent 100%),var(--lastra);border:1px solid color-mix(in srgb,var(--al,#45d995) 42%,transparent)}
 :where([data-tocco][data-tema="scuro"]) .al-cerchio{box-shadow:0 0 0 12px color-mix(in srgb,var(--al) 8%,transparent),0 0 60px -6px color-mix(in srgb,var(--al) 65%,transparent)}
 :where([data-tocco][data-tema="scuro"]) .al-giro{border-width:2px;background:rgba(255,255,255,.035)}
 :where([data-tocco][data-tema="scuro"]) .al-tondo.att .al-giro{box-shadow:0 0 0 6px color-mix(in srgb,var(--al) 26%,transparent),0 0 32px -4px var(--al)}
 :where([data-tocco][data-tema="scuro"]) .al-tessera{border-width:1px;border-color:color-mix(in srgb,var(--al) 55%,transparent);border-radius:18px;box-shadow:var(--rilievo)}
 /* tasti in basso, rotellina e finestre */
 :where([data-tocco][data-tema="scuro"]) #barra-tocco{background:#0a0f1c;border-top:1px solid rgba(150,175,235,.1)}
 :where([data-tocco][data-tema="scuro"]) #barra-tocco button{border:1px solid transparent;background:transparent;color:var(--muto2);font-family:"Casa Monitor",Inter,"Segoe UI",system-ui,sans-serif;font-weight:700;border-radius:20px}
 :where([data-tocco][data-tema="scuro"]) #barra-tocco button.att{background:linear-gradient(180deg,rgba(255,200,87,.18),rgba(255,200,87,.07));border-color:rgba(255,200,87,.44);color:var(--accento);box-shadow:0 0 30px -9px rgba(255,200,87,.55)}
 :where([data-tocco][data-tema="scuro"]) #rotella{background:var(--lastra);border:1px solid rgba(150,175,235,.15);box-shadow:var(--rilievo);color:var(--muto2)}
 :where([data-tocco][data-tema="scuro"]) dialog{background:var(--lastra);border:1px solid rgba(150,175,235,.22);border-radius:24px;box-shadow:0 30px 70px -20px #000}
 :where([data-tocco][data-tema="scuro"]) dialog::backdrop{background:rgba(4,7,15,.76)}
 .attesa{position:fixed;inset:0;z-index:80;background:var(--fondo)}
 #buio{position:fixed;inset:0;background:#000;z-index:100;display:flex;align-items:center;justify-content:center;color:#555;font-size:18px}
 dialog.tastierino{width:min(360px,94vw);text-align:center;padding:14px}
 dialog.tastierino .punti{height:34px;font-size:30px;letter-spacing:10px;margin:4px 0}
 dialog.tastierino .tasti{display:grid;grid-template-columns:repeat(3,1fr);gap:8px}
 dialog.tastierino .btn{font-size:24px;min-height:58px;margin:0}
 /* poco spazio in altezza (7 pollici, o monitor grande ingrandito): piu compatto. Le classi le mette lo script */
 html[data-tocco] #app{min-height:0}
 html.basso main{padding-top:6px!important;padding-bottom:80px!important} html.basso header{padding-bottom:4px!important} html.basso h1{font-size:18px;margin:0}
 html.basso #adesso b{display:inline!important;font-size:24px!important;margin-right:10px} html.basso #adesso span{font-size:13px}
 html.basso #generale .riquadro{padding:6px 14px;margin-bottom:0}
 html[data-tocco] .manopola{max-width:clamp(200px,calc(var(--alto,720px) - 550px),420px)}
 html[data-tocco] #zone{display:flex;flex-wrap:wrap;justify-content:center;align-items:stretch;margin:0}
 html[data-tocco] #zone>.zona{flex:1 1 0;width:auto;min-width:250px;max-width:640px}
 html[data-tocco] #zone.tante>.zona{flex:0 0 calc((100% - 46px)/4);max-width:none}
 html[data-tocco][data-colonne="3"] #zone.tante>.zona{flex-basis:calc((100% - 32px)/3)}
 html[data-tocco] #zone>.riquadro{flex:1}
 html[data-tocco] #zone-riquadro{position:relative;margin:16px 0}
 html[data-tocco] #zone-finestra.pagine{overflow:clip;overflow-clip-margin:12px;touch-action:none}
 html[data-tocco] #vista:has(#editor:not(:empty)) #zone-finestra{touch-action:auto}
 html[data-tocco] #zone-finestra.pagine #zone{row-gap:40px;align-content:flex-start}
 .tacche{position:absolute;right:-11px;top:50%;transform:translateY(-50%);display:flex;flex-direction:column;gap:8px}
 .tacche i{width:7px;height:8px;border-radius:7px;background:var(--muto);opacity:.45;transition:height .2s}
 .tacche i.on{height:26px;background:var(--accento);opacity:1}
 html[data-tocco] #zone.stretta .piede:not(:has(.tardi)),html[data-tocco] #zone.stretta .manopola+.muto{display:none}
 .altre-stanze[hidden],.tacche[hidden]{display:none}
 .altre-stanze{display:block;width:100%;margin:8px 0 0;padding:4px;border:0;background:none;color:var(--muto);font:inherit;font-size:15px;font-weight:700;
   white-space:nowrap;overflow:hidden;text-overflow:ellipsis;text-transform:none;letter-spacing:0;min-height:0;box-shadow:none}
 html[data-tocco] .zona{gap:6px;padding:12px} html[data-tocco] .zona .capo{min-height:62px;gap:4px} html[data-tocco] .comanda-tutte{display:none}
 html[data-tocco] .frecce .btn{width:58px;height:58px;min-width:58px;min-height:58px}
 html.basso #zone{gap:10px} html[data-tocco].basso #zone-riquadro{margin:8px 0} html.basso .zona{padding:10px;gap:6px} html.basso .zona .capo{min-height:60px;gap:4px}
 html.basso .frecce{gap:36px} html.basso .frecce .btn{width:60px;height:60px;min-width:60px;font-size:30px;flex:none}
 html.basso #barra-tocco{padding:6px 12px} html.basso #barra-tocco button{min-height:54px}
 html.basso .all-stato{padding:8px;margin-top:8px} html.basso .al-cerchio{width:100px;height:100px;margin:2px auto 6px;border-width:5px}
 html.basso .al-cerchio svg{width:46px;height:46px} html.basso .all-scritta{margin-bottom:0;font-size:22px}
 html.basso .al-tasti{margin-top:8px} html.basso .al-giro{width:66px;height:66px}
 html.medio .frecce{gap:48px} html.medio .frecce .btn{width:70px;height:70px;min-width:70px}
 html[data-tocco].bassissimo .manopola{max-width:200px} html.bassissimo dialog.tastierino h3{display:none} html.bassissimo dialog.tastierino .btn{min-height:52px}
 /* monitor in verticale: termometri a due colonne, e nello screensaver l'ora in alto e le stanze due per riga.
    Qui --u e un punto del disegno su 800x1280 */
 html[data-tocco].verticale #zone>.zona,html[data-tocco][data-colonne].verticale #zone.tante>.zona{flex:0 0 calc((100% - 16px)/2);min-width:0}
 @media (max-width:520px){html[data-tocco].verticale #zone>.zona{flex:0 0 100%}}
 html.verticale #riposo.casa .zona-ora{bottom:calc(var(--u)*(var(--righe,3)*233 + 60))}
 html.verticale #riposo .stanze{display:grid;grid-template-columns:1fr 1fr;grid-auto-rows:calc(var(--u)*215);gap:calc(var(--u)*18) calc(var(--u)*26);left:calc(var(--u)*36);right:calc(var(--u)*36);bottom:calc(var(--u)*36);height:auto}
 html.verticale #riposo .stanze[hidden]{display:none}
 html.verticale #riposo .stanze button{padding-top:calc(var(--u)*16);gap:calc(var(--u)*3);border-top-width:calc(var(--u)*5)}
 html.verticale #riposo .stanze .nome{font-size:calc(var(--u)*28)} html.verticale #riposo .stanze .gradi{font-size:calc(var(--u)*76)}
 html.verticale #riposo .stanze .um{font-size:calc(var(--u)*22)} html.verticale #riposo .stanze .resta{font-size:calc(var(--u)*32)}
 html.verticale #riposo .stanze svg{width:calc(var(--u)*24);height:calc(var(--u)*30)}
 html.verticale #riposo .detto{bottom:calc(var(--u)*(var(--righe,3)*233 + 40));white-space:normal;text-align:center}
 /* le scritte stanno sempre nel loro tasto: se non ci stanno le rimpicciolisce lo script */
 html[data-tocco] #zone .zona .modi .btn,html[data-tocco] #zone .zona .azioni .btn,html[data-tocco] #generale .btn,html[data-tocco] #generale .seg button{min-width:0;padding-left:3px;padding-right:3px;letter-spacing:0;white-space:nowrap;overflow:hidden}
 html[data-tocco] #zone .zona .frecce .btn{padding:0}
 html[data-tocco] #generale .seg button{padding-left:9px;padding-right:9px}
 html[data-tocco] #barra-tocco button{min-width:0;overflow:hidden}
 html[data-tocco] #barra-tocco button span{white-space:nowrap}
 /* la rotellina sta nell'intestazione, che deve essere alta abbastanza da contenerla */
 html[data-tocco] header{min-height:58px} html.basso header{min-height:46px}
 /* telefono e tablet piccoli: tasti in basso con l'icona sopra la scritta; i monitor della Raspberry sono piu larghi */
 @media (max-width:760px){
  html[data-tocco] #barra-tocco,html[data-tocco] #barra-tocco.tante{gap:4px;padding:6px 6px 8px}
  html[data-tocco] #barra-tocco button,html[data-tocco] #barra-tocco.tante button{flex:1 1 0;flex-direction:column;justify-content:center;gap:3px;height:60px;min-height:58px;padding:0 2px;border-radius:16px}
  html[data-tocco] #barra-tocco svg{width:24px;height:24px}
  html[data-tocco] #barra-tocco button span{font-size:12px;line-height:1.1}
 }
 @media (max-width:720px) and (orientation:portrait){
  /* titolo, ora e rotellina in cima, come sul monitor */
  html[data-tocco] main header{display:flex!important;min-height:50px;margin:0;padding-bottom:4px;padding-right:58px}
  html[data-tocco] main header #titolo{display:block!important;font-size:16px;margin:0;letter-spacing:1px}
  html[data-tocco] main header #adesso{display:block!important}
  html[data-tocco] main header #adesso b{font-size:24px} html[data-tocco] main header #adesso span{font-size:11px}
  html[data-tocco] #rotella{width:46px;height:44px;top:10px;right:12px} html[data-tocco] #rotella svg{width:26px;height:26px}
  html[data-tocco] #generale .riquadro{gap:6px;flex-wrap:nowrap}
  html[data-tocco] #generale .btn.gelo{min-width:44px} html[data-tocco] #generale .btn.gelo .lungo{display:none}
  html[data-tocco] #generale .btn.gelo .corto{display:inline;font-size:0} html[data-tocco] #generale .btn.gelo .corto::before{content:"❄";font-size:20px}
 }
 @media (max-width:340px){html[data-tocco] main header #adesso span{display:none!important}}
 @media (max-width:520px) and (orientation:portrait){
  html[data-tocco] main{padding-left:10px;padding-right:10px}
  html[data-tocco][data-colonne].verticale #zone>.zona,html[data-tocco][data-colonne].verticale #zone.tante>.zona{flex:0 0 100%;min-width:0}
  html[data-tocco] #zone>.zona{gap:4px;padding:8px} html[data-tocco] #zone .zona .capo{min-height:44px;gap:2px}
  html[data-tocco] #zone .manopola{max-width:200px}
  html[data-tocco] #zone .frecce .btn{width:46px;height:46px;min-width:46px;min-height:46px;font-size:26px}
  html[data-tocco] #zone .zona .modi .btn{min-height:44px}
 }
</style>
<script>
(()=>{
  const NOMI = {termostato:"Termostato", allarme:"Allarme", energia:"Energia", luci:"Luci", prese:"Prese"};
  const barra = el("div"); barra.id = "barra-tocco";
  const buio = el("div"); buio.id = "buio"; buio.hidden = true;
  const riposo = el("div"), ore = el("b"), giorno = el("span"); riposo.id = "riposo"; riposo.hidden = true;
  const quadrante = el("div","","quadrante"), zonaOra = el("div","","zona-ora"), termo = el("div","","termo"), foto = el("img"); foto.alt = ""; foto.hidden = true;
  zonaOra.append(ore, giorno); quadrante.append(zonaOra, termo);
  const carte = el("div","","stanze"), detto = el("p","","detto"); carte.hidden = detto.hidden = true;
  riposo.append(foto, quadrante, carte, detto);
  // la rotellina: il pannello completo, come da telefono, dopo la password
  const rotella = el("button"); rotella.type = "button"; rotella.id = "rotella"; rotella.setAttribute("aria-label","Impostazioni");
  rotella.innerHTML = '<svg viewBox="0 0 24 24" width="32" height="32" fill="none" stroke="currentColor" stroke-width="1.8" aria-hidden="true"><circle cx="12" cy="12" r="3.2"/><path d="M19.4 13a7.5 7.5 0 0 0 0-2l2-1.600-2-3.400-2.400 1a7.500 7.500 0 0 0-1.700-1L15 3.400h-4l-.400 2.600a7.500 7.500 0 0 0-1.700 1l-2.400-1-2 3.400L6.600 11a7.500 7.500 0 0 0 0 2l-2 1.600 2 3.400 2.400-1a7.500 7.500 0 0 0 1.700 1l.400 2.600h4l.400-2.600a7.500 7.500 0 0 0 1.700-1l2.400 1 2-3.400z"/></svg>';
  rotella.onclick = () => {location.href = "/accesso"};
  document.body.append(barra, rotella, riposo, buio);
  let scatti = [], gradi = [], stanze = [], quale = -1, cambiata = 0;
  // le stanze in basso: un tocco accende o spegne, senza chiudere lo screensaver
  const FIAMMELLA = '<svg viewBox="-1 -1 26 32" aria-hidden="true"><path class="fuori" d="M12 0C13 6 21 9 21 18a9 9 0 0 1-18 0C3 13 6 10 8 8c0 4 2 5 3 5C9 8 10 3 12 0Z"/><path class="dentro" d="M12 13c1 4 5 5 5 9a5 5 0 0 1-10 0c0-4 4-5 5-9Z"/></svg>';
  const lampi = {}, inCorso = {};
  let disegnateStanze = "", viaDetto = null;
  const avvisa = testo => {detto.textContent = testo; detto.hidden = false; clearTimeout(viaDetto); viaDetto = setTimeout(()=>detto.hidden = true, 4000)};
  const disegnaStanze = () => {
    const chiave = JSON.stringify(stanze.map(x=>[x.id,x.nome,x.azione]));
    if(chiave!==disegnateStanze){
      disegnateStanze = chiave;
      carte.classList.toggle("tante", stanze.length>4);
      carte.replaceChildren(...stanze.map(x=>{
        const b = el("button"), capo = el("span","","capo"), fiamma = el("span"); b.type = "button"; b.dataset.id = x.id;
        fiamma.innerHTML = FIAMMELLA;
        capo.append(el("span",x.nome,"nome"), fiamma.firstChild);
        b.append(capo, el("span","","gradi"), el("span","","um"), el("span","","resta"));
        b.onclick = e => {e.stopPropagation(); tocca(x.id)};
        return b;
      }));
    }
    stanze.forEach((x,n)=>{
      const b = carte.children[n], si = x.acceso || lampi[x.id]>Date.now();
      b.classList.toggle("si", !!si); b.classList.toggle("accesa", x.fiamma);
      const gradi_ = x.temp===null || x.temp===undefined ? "—" : x.temp.toFixed(1).replace(".",",")+"°";
      const um = x.umidita===null || x.umidita===undefined ? "" : "Umidità "+Math.round(x.umidita)+"%";
      if(b.children[1].textContent!==gradi_) b.children[1].textContent = gradi_;
      if(b.children[2].textContent!==um) b.children[2].textContent = um;
      b.setAttribute("aria-pressed", !!si); b.setAttribute("aria-label", x.nome+" "+gradi_+(x.fiamma ? ", riscaldamento acceso" : ""));
    });
    conta();
  };
  // il tempo che rimane: l'ora di fine si fissa quando arriva il dato, poi scorre da sola
  const arrivate = lista => lista.map(x=>(x.fine = x.resta ? Date.now()+x.resta*1000 : null, x));
  const due = n => String(n).padStart(2,"0");
  const conta = () => stanze.forEach((x,n)=>{
    const b = carte.children[n];
    if(!b) return;
    let testo = "";
    if(x.acceso && x.fine){
      const s = Math.ceil((x.fine-Date.now())/1000);
      if(s>0) testo = (s>=3600 ? Math.floor(s/3600)+":"+due(Math.floor(s/60)%60) : Math.floor(s/60))+":"+due(s%60);
      else{x.acceso = false; x.fine = null; b.classList.remove("si"); b.setAttribute("aria-pressed", false)}    // scaduto
    }
    if(b.children[3].textContent!==testo) b.children[3].textContent = testo;
  });
  setInterval(()=>{if(!riposo.hidden && !carte.hidden) conta()},200);
  const tocca = async id => {
    const x = stanze.find(y=>y.id===id);
    if(!x || x.azione==="niente" || inCorso[id]) return;
    inCorso[id] = true; detto.hidden = true;
    if(x.azione==="scenario"){lampi[id] = Date.now()+2500} else x.acceso = !x.acceso;      // subito: poi conferma la Raspberry
    disegnaStanze();
    try{
      const r = await invia("/api/schermo/tocco",{id}), j = await r.json().catch(()=>({}));
      if(r.ok){stanze = arrivate(j.stanze); if(j.messaggio) avvisa(j.messaggio)}
      else{delete lampi[id]; if(x.azione==="scalda") x.acceso = !x.acceso; avvisa(typeof j.detail==="string" ? j.detail : "Non riuscito")}
    }catch(e){delete lampi[id]; if(x.azione==="scalda") x.acceso = !x.acceso; avvisa("La Raspberry non risponde")}
    delete inCorso[id]; disegnaStanze();
  };
  // lo screensaver: nero, orologio (anche con le temperature) o foto, tutto in posizioni fisse
  let disegnate = "";
  const orologio = () => {
    const d = new Date(Date.now()+(scartoOra===null ? -new Date().getTimezoneOffset()*60000 : scartoOra));
    const ora = d.toLocaleTimeString("it-IT",ore12({timeZone:"UTC", hour:"2-digit", minute:"2-digit"}));
    const conFoto = conf.saver==="foto" && scatti.length>0, nero = conf.saver==="nero";
    const conStanze = conf.saver==="termostati";
    riposo.classList.toggle("nero", nero); riposo.classList.toggle("con-foto", conFoto); riposo.classList.toggle("casa", conStanze);
    carte.hidden = !conStanze; if(!conStanze) detto.hidden = true;
    foto.hidden = !conFoto;
    if(conFoto && (quale<0 || Date.now()-cambiata>=conf.foto_ogni*1000)){
      quale = (quale+1)%scatti.length; cambiata = Date.now(); foto.src = "/api/foto/"+scatti[quale];
    }
    const mostraOra = !nero && (!conFoto || conf.foto_ora), mostraGradi = !nero && gradi.length>0 && (conf.saver==="temperature" || conFoto && conf.foto_temp);
    ore.hidden = giorno.hidden = !mostraOra; termo.hidden = !mostraGradi;
    quadrante.hidden = !mostraOra && !mostraGradi;
    ore.textContent = ora;
    giorno.textContent = d.toLocaleDateString("it-IT",{timeZone:"UTC", weekday:"long", day:"numeric", month:"long"});
    // le misure dipendono solo dallo schermo e da quanti sensori hai scelto, mai dai valori del momento
    const quanti = mostraGradi ? gradi.length : 0;
    riposo.classList.toggle("con-gradi", quanti>0); riposo.classList.toggle("tanti", quanti>8);
    const inPiedi = innerHeight>innerWidth;
    let lato = (inPiedi ? Math.min(innerWidth*.3, innerHeight*.25) : Math.min(innerWidth*.22, innerHeight*.4))/scala;
    if(conFoto) lato *= .42; else if(quanti) lato *= .7;
    ore.style.fontSize = lato+"px"; giorno.style.fontSize = lato*.19+"px"; giorno.style.marginTop = lato*.12+"px";
    if(conStanze){
      const u = (inPiedi ? Math.min(innerWidth/800, innerHeight/1280) : Math.min(innerWidth/1920, innerHeight/1080))/scala;
      riposo.style.setProperty("--u", u+"px");
      riposo.style.setProperty("--righe", Math.ceil(stanze.length/2));
      ore.style.fontSize = (inPiedi ? (ora.length>5 ? 200 : 285) : (ora.length>5 ? 390 : 540))*u+"px"; giorno.style.fontSize = (inPiedi ? 40 : 56)*u+"px"; giorno.style.marginTop = 14*u+"px";
      disegnaStanze();
    }
    const chiave = JSON.stringify(gradi.map(x=>[x.nome,x.sotto]));
    if(chiave!==disegnate){        // i riquadri si rifanno solo se cambiano i nomi
      disegnate = chiave;
      termo.replaceChildren(...gradi.map(x=>{
        const c = el("div"); c.append(el("em"), el("small",x.nome)); if(x.sotto) c.append(el("i",x.sotto)); return c;
      }));
    }
    gradi.forEach((x,n)=>{
      const testo = x.gradi===null ? "—" : x.gradi.toFixed(1).replace(".",",")+"°", em = termo.children[n].firstChild;
      if(em.textContent!==testo) em.textContent = testo;
    });
    termo.style.fontSize = Math.max(10, Math.min(innerWidth*.22, innerHeight*.4)/scala*(quanti>8 ? .055 : quanti>4 ? .068 : .082))*(conFoto ? .65 : 1)+"px";
  };
  // la misura delle cose: su un monitor grande si ingrandisce la pagina (non il browser)
  let scala = 1;
  const misura = () => {
    const g = conf ? conf.grandezza : "auto";
    scala = g==="auto" ? (innerWidth>=1900 ? 1.25 : 1) : +g;
    const alto = innerHeight/scala, radice = document.documentElement;
    radice.style.zoom = scala;
  radice.style.setProperty("--alto", alto+"px");
    radice.classList.toggle("basso", alto<=760);
    radice.classList.toggle("medio", alto>=680 && alto<=760);
    radice.classList.toggle("bassissimo", alto<=520);
    radice.classList.toggle("verticale", innerHeight>innerWidth);
  };
  addEventListener("resize", ()=>misura());
  let conf = null, versione = null, ultimoTocco = Date.now(), ultimoGiro = Date.now(), sveglio = 0, urgente = false, ricaricato = new Date().getDate();
  const icone = {termostato:()=>{const s = el("span"); s.innerHTML = TERMOMETRO; return s}, energia:()=>{const s = el("span"); s.innerHTML = '<svg viewBox="0 0 24 24" width="28" height="28" fill="currentColor" aria-hidden="true"><path d="M13 2 4 14h6l-1 8 9-12h-6z"/></svg>'; return s},
    allarme:()=>disegnoAllarme("chiuso",28),
    luci:()=>{const s = el("span"); s.innerHTML = LAMPADINA; return s}, prese:()=>{const s = el("span"); s.innerHTML = POWER; return s}};
  // di ogni scheda si tiene l'immagine di come appariva: e quella che entra di fianco mentre si trascina
  const vista = $("#vista"), fotografie = {};
  const fotografa = () => {
    if(conf && conf.scorri==="animato" && conf.sezioni.includes(pagina) && vista.childElementCount) fotografie[pagina] = vista.cloneNode(true);
  };
  const mostra = p => {
    if(pagina!==p){fotografa(); document.documentElement.dataset.scheda = p; vaiA(p); scrollTo(0,0)}
    for(const b of barra.children) b.classList.toggle("att", b.dataset.s===p);
  };
  const disegnaBarra = () => {
    if(barra.dataset.sezioni===conf.sezioni.join()) return;
    barra.dataset.sezioni = conf.sezioni.join();
    barra.replaceChildren(...conf.sezioni.map(s=>{
      const b = el("button"); b.type = "button"; b.dataset.s = s; b.append(icone[s](), el("span",NOMI[s])); b.onclick = () => mostra(s); return b;
    }));
    barra.hidden = conf.sezioni.length<2;
    barra.classList.toggle("tante", conf.sezioni.length>3);
    mostra(conf.sezioni.includes(pagina) ? pagina : conf.sezioni[0]);
  };
  const chiudiFinestre = () => {
    for(const d of document.querySelectorAll("dialog[open]")){
      const annulla = d.querySelector("[data-annulla]") || d.querySelector("#no");
      if(annulla) annulla.click(); else d.close();
    }
  };
  mostraRicerca = () => {}; mostraTrovati = () => {};          // le ricerche partite dal telefono restano sul telefono
  raptorClick.ascolta(()=>conf);
  addEventListener("contextmenu", e=>e.preventDefault());
  // tastierino per il PIN: sul monitor non c'e la tastiera
  chiediPin = titolo => new Promise(fatto=>{
    const d = el("dialog","","tastierino"), punti = el("div","","punti"), tasti = el("div","","tasti");
    let pin = "";
    const chiudi = v => {d.close(); d.remove(); fatto(v)};
    const scrivi = () => {punti.textContent = "●".repeat(pin.length); ok.disabled = pin.length<4};
    for(const n of "123456789") tasti.append(bottone(n,"",()=>{if(pin.length<8){pin += n; scrivi()}}));
    const via = bottone("⌫","",()=>{pin = pin.slice(0,-1); scrivi()}), zero = bottone("0","",()=>{if(pin.length<8){pin += "0"; scrivi()}}),
      ok = bottone("OK","giallo",()=>chiudi(pin)), no = bottone("Annulla","",()=>chiudi(null));
    no.dataset.annulla = "1"; no.style.marginTop = "8px"; no.style.width = "100%";
    tasti.append(via, zero, ok);
    d.append(el("h3",titolo+" · PIN"), punti, tasti, no); d.addEventListener("cancel", e=>{e.preventDefault(); chiudi(null)});
    document.body.append(d); scrivi(); d.showModal();
  });
  // si cambia scheda trascinando: la pagina segue il dito e la vicina entra di fianco.
  // Come sul telefono: dito a sinistra = la successiva (quella a destra nella barra), dito a destra = la precedente. A giro.
  let parte = null, coperta = null, inVolo = 0, giroDisegno = 0;
  const scorreDiLato = x => {
    for(; x && x!==document.body; x = x.parentElement)
      if(x.scrollWidth>x.clientWidth+2 && /auto|scroll/.test(getComputedStyle(x).overflowX)) return true;
    return false;
  };
  const vicinaA = verso => {const s = conf.sezioni; return s[(s.indexOf(pagina)+(verso>0 ? s.length-1 : 1))%s.length]};
  const vicina = (p, verso) => {        // verso +1: entra da sinistra (indietro); -1: entra da destra (avanti)
    const strato = el("div","","vicina"), corpo = el("main");
    corpo.append(fotografie[p] ? fotografie[p].cloneNode(true) : el("div",NOMI[p],"vicina-nome"));
    strato.append(corpo);
    strato.style.top = Math.max(0, (vista.getBoundingClientRect().top + scrollY*scala)/scala)+"px";
    strato.style.bottom = barra.hidden ? "0px" : barra.offsetHeight+"px";
    document.body.append(strato);
    return strato;
  };
  const sposta = (g, dx) => {           // dx in punti dello schermo
    vista.style.transform = "translate3d("+dx/scala+"px,0,0)";
    g.strato.style.transform = "translate3d("+(dx-g.verso*innerWidth)/scala+"px,0,0)";
  };
  const ferma = () => {vista.style.transition = vista.style.transform = vista.style.willChange = ""};
  const scopriPagina = () => {if(coperta){coperta.remove(); coperta = null}};
  const lascia = () => {                // il gesto si abbandona: tutto torna com'era
    if(parte && parte.g) parte.g.strato.remove();
    if(parte && parte.asse==="p"){sfoglia.mossa = false; vaiStanze(sfoglia.ora)}
    parte = null; ferma();
  };
  const pronta = () => !!vista.querySelector(pagina==="luci" || pagina==="prese" ? ".c, .riquadro" : "#zone .zona, #pinze > *, .al-tondo, .en-vuoto:not([hidden])") && !/Leggo/.test(vista.textContent);
  const arrivata = (g, passa) => {
    inVolo = 0; ferma();
    g.strato.remove();                  // le pagine cercano i pezzi per nome: la copia non deve farsi trovare
    if(!passa) return;
    mostra(g.p);
    // la pagina vera si disegna sotto l'immagine, che resta finche i dati non sono arrivati
    coperta = g.strato; coperta.style.transform = ""; document.body.append(coperta);
    const dal = Date.now(), mia = coperta;
    const controlla = () => {
      if(coperta!==mia) return;
      if(pagina===g.p && Date.now()-dal<2000 && (Date.now()-dal<120 || !pronta())) setTimeout(controlla,80); else scopriPagina();
    };
    controlla();
  };
  const scorri = (g, passa) => {
    for(const x of [vista, g.strato]) x.style.transition = "transform .22s cubic-bezier(.2,.7,.3,1)";
    sposta(g, passa ? g.verso*innerWidth : 0);
    if(passa) for(const b of barra.children) b.classList.toggle("att", b.dataset.s===g.p);
    inVolo = setTimeout(()=>arrivata(g,passa), 240);
  };
  const muove = e => {
    if(!parte || parte.riposo) return;
    if(e.touches.length>1){lascia(); return}
    const t = e.touches[0], dx = t.clientX-parte.x, dy = t.clientY-parte.y;
    if(!parte.asse){                    // si decide una volta sola: di lato cambia scheda, in su e giu scorre la pagina
      if(Math.hypot(dx,dy)<14) return;
      const lato = Math.abs(dx)>Math.abs(dy)*1.3 && conf && conf.scorri!=="spento" && conf.sezioni.length>1 && conf.sezioni.includes(pagina)
        && buio.hidden && !document.querySelector("dialog[open]");
      // in su e giu sul termostato, se le stanze sono piu di una riga, si sfogliano le righe
      const stanze = !lato && Math.abs(dy)>Math.abs(dx)*1.3 && pagina==="termostato" && sfoglia.quante>1 && orariDi===null
        && buio.hidden && !document.querySelector("dialog[open]");
      parte.asse = lato ? "x" : stanze ? "p" : "y";
      if(stanze){
        scopriPagina(); sfoglia.mossa = true;
        const premuto = parte.cosa.closest("button"); if(premuto) premuto.dispatchEvent(new PointerEvent("pointercancel"));
      }
      if(lato){
        scopriPagina(); if(conf.scorri==="animato") vista.style.willChange = "transform";
        // un tasto tenuto premuto smette di ripetersi: il dito sta scorrendo
        const premuto = parte.cosa.closest("button"); if(premuto) premuto.dispatchEvent(new PointerEvent("pointercancel"));
      }
    }
    if(parte.asse==="p"){
      if(e.cancelable) e.preventDefault();
      parte.dy = dy; parte.scia.push([e.timeStamp, t.clientY]); if(parte.scia.length>12) parte.scia.shift();
      if(!giroDisegno) giroDisegno = requestAnimationFrame(()=>{giroDisegno = 0; if(parte && parte.asse==="p") tiraStanze(parte.dy/scala)});
      return;
    }
    if(parte.asse!=="x") return;
    // il movimento di lato e nostro: se lo si lascia anche al browser, il tocco seguente va perso
    if(e.cancelable) e.preventDefault();
    if(conf.scorri!=="animato") return;          // senza animazione la scheda cambia quando il dito si alza
    const verso = dx>0 ? 1 : -1;
    if(!parte.g || parte.g.verso!==verso){
      if(parte.g) parte.g.strato.remove();
      const p = vicinaA(verso);
      parte.g = {verso, p, strato: vicina(p,verso)};
    }
    parte.dx = dx; parte.scia.push([e.timeStamp, t.clientX]); if(parte.scia.length>12) parte.scia.shift();
    if(!giroDisegno) giroDisegno = requestAnimationFrame(()=>{giroDisegno = 0; if(parte && parte.g) sposta(parte.g, parte.dx)});
  };
  const finisce = e => {
    const da = parte; parte = null;
    if(!da) return;
    const t = e.changedTouches[0], dx = t.clientX-da.x, dy = t.clientY-da.y;
    if(da.riposo){        // sul salvaschermo anche una strisciata lo toglie soltanto (il tocco semplice lo fa gia)
      if(!nellApp && Math.hypot(dx,dy)>=Math.max(60, innerWidth*.08)) riposo.onclick();
      return;
    }
    if(da.asse==="p"){      // una riga alla volta: oltre un settimo dello schermo, o con un colpetto
      sfoglia.mossa = false;
      const prima = da.scia.find(([q])=>e.timeStamp-q<=120), verso = dy<0 ? 1 : -1;
      const v = prima && e.timeStamp>prima[0] ? (t.clientY-prima[1])/(e.timeStamp-prima[0]) : 0;
      const passa = Math.abs(dy)>innerHeight*.15 || Math.abs(dy)>40 && v*verso<-.35;
      vaiStanze(sfoglia.ora + (passa ? verso : 0), true);
      return;
    }
    if(da.asse==="x" && conf && conf.scorri==="subito"){
      if(Math.abs(dx)>=Math.min(Math.max(60, innerWidth*.08), 160) && Math.abs(dx)>Math.abs(dy)) mostra(vicinaA(dx>0 ? 1 : -1));
      return;
    }
    if(!da.g) return;
    // passa se si e andati oltre un terzo abbondante dello schermo, oppure con un colpetto veloce
    const da_poco = da.scia.find(([q])=>e.timeStamp-q<=120);
    const v = da_poco && e.timeStamp>da_poco[0] ? (t.clientX-da_poco[1])/(e.timeStamp-da_poco[0]) : 0;
    scorri(da.g, dx*da.g.verso>0 && (Math.abs(dx)>innerWidth*.4 || Math.abs(dx)>40 && v*da.g.verso>.35));
  };
  const annulla = () => {
    if(parte && parte.g) scorri(parte.g,false);
    if(parte && parte.asse==="p"){sfoglia.mossa = false; vaiStanze(sfoglia.ora, true)}
    parte = null;
  };
  // ascolta per ultimo: se il dito e sul pallino della manopola, la pagina ha gia fermato il tocco
  addEventListener("touchstart", e=>{
    if(e.touches.length>1){if(parte) lascia(); return}
    const t = e.touches[0];
    parte = !inVolo && !e.defaultPrevented && !e.target.closest("dialog, input, select, textarea, .ordina, #rotella, .q-lato") && !scorreDiLato(e.target)
      ? {x:t.clientX, y:t.clientY, riposo:!riposo.hidden, cosa:e.target, scia:[]} : null;
    // movimento e fine si ascoltano su cio che si e toccato: se intanto il pannello lo ridisegna, il gesto non si perde
    if(parte) for(const [tipo,fa] of [["touchmove",muove],["touchend",finisce],["touchcancel",annulla]]) e.target.addEventListener(tipo, fa, {passive:tipo!=="touchmove"});
  }, {passive:true});
  // mouse: la freccia compare solo quando lo muovi; disabilitato dalle impostazioni, resta solo il dito
  let puntatore = "", toccato = false, viaTopo = null;
  const topo = e => {
    if(e.pointerType) puntatore = e.pointerType;
    const delMouse = e.type==="wheel" || (e.pointerType ? e.pointerType==="mouse" : e.type.startsWith("mouse") && puntatore==="mouse");
    const radice = document.documentElement;
    if(!delMouse){
      if(e.type==="pointerdown" && e.pointerType){toccato = true; radice.classList.remove("topo")}
      return;
    }
    if(conf && conf.mouse===false){e.preventDefault(); e.stopImmediatePropagation(); radice.classList.remove("topo"); return}
    if(e.type==="pointermove" || e.type==="pointerdown"){
      radice.classList.add("topo"); clearTimeout(viaTopo); viaTopo = setTimeout(()=>radice.classList.remove("topo"), 5000);
    }
  };
  for(const tipo of ["pointerover","pointerenter","pointerdown","pointerup","pointermove","mouseover","mousedown","mouseup","mousemove","click","dblclick","auxclick","contextmenu","wheel"])
    addEventListener(tipo, topo, {capture:true, passive:false});
  // il primo tocco sul salvaschermo lo toglie soltanto: non preme quello che c'e sotto
  for(const tipo of ["pointerdown","scroll","touchmove"]) addEventListener(tipo, e=>{if(e.target!==riposo && !riposo.contains(e.target) && e.target!==buio) ultimoTocco = Date.now()}, {capture:true, passive:true});
  const risveglia = () => {
    ultimoTocco = Date.now(); riposo.hidden = true;
    if(ripasso && conf){ripasso = 0; mostra(conf.sezioni[0])}       // svegliato durante il ripasso: subito la prima scheda
  };
  // nell'app il gesto che mostra i tasti di Android non deve chiudere lo screensaver: si tiene premuto
  const nellApp = document.documentElement.hasAttribute("data-app");
  let suggerisci = () => {};
  riposo.onclick = () => nellApp ? suggerisci() : risveglia();
  if(nellApp){
    const rilascio = navigator.userAgent.match(/RaptorApp\/([0-9.]+)/);
    if(rilascio) riposo.append(el("p","App Raptor Hub "+rilascio[1],"rilascio"));
    const come = el("p","Tieni premuto per entrare","come"), cerchio = el("div","","tenuto");
    cerchio.innerHTML = '<svg viewBox="0 0 100 100" aria-hidden="true"><circle cx="50" cy="50" r="44"/><circle class="pieno" cx="50" cy="50" r="44"/></svg>';
    come.hidden = cerchio.hidden = true; riposo.append(come, cerchio);
    let attesa = null, da = null, viaCome = null, fermaClick = 0, entrato = false;
    const molla = () => {clearTimeout(attesa); attesa = da = null; cerchio.hidden = true};
    suggerisci = () => {come.hidden = false; clearTimeout(viaCome); viaCome = setTimeout(()=>come.hidden = true, 3000)};
    riposo.addEventListener("pointerdown", e=>{
      molla();
      if(!e.isPrimary || e.target.closest(".stanze button")) return;      // le stanze si accendono con un tocco
      da = [e.clientX, e.clientY];
      cerchio.style.left = e.clientX/scala+"px"; cerchio.style.top = e.clientY/scala+"px"; cerchio.hidden = false;
      attesa = setTimeout(()=>{
        molla(); come.hidden = true; entrato = true; fermaClick = Date.now()+60000;
        risveglia(); mostra(conf.sezioni[0]); scrollTo(0,0);       // in cima, dove c'e la rotellina
      }, 1500);
    });
    addEventListener("pointermove", e=>{if(da && Math.hypot(e.clientX-da[0], e.clientY-da[1])>24) molla()}, {capture:true, passive:true});
    const alzato = () => {molla(); if(entrato){entrato = false; fermaClick = Date.now()+400}};
    for(const tipo of ["pointerup","pointercancel"]) addEventListener(tipo, alzato, {capture:true, passive:true});
    // il dito che si alza dopo essere entrati non deve premere cio che ora c'e sotto (ne suonare)
    if(window.raptorClick) raptorClick.muta = ()=>Date.now()<fermaClick;
    addEventListener("click", e=>{if(Date.now()<fermaClick){e.preventDefault(); e.stopImmediatePropagation()}}, {capture:true});
    addEventListener("pointerdown", ()=>{if(!entrato) fermaClick = 0}, {capture:true, passive:true});
  }
  buio.onclick = () => {if(conf && conf.attivo){sveglio = Date.now(); ultimoTocco = Date.now(); buio.hidden = true}};
  let notte = false, ripasso = 0, ripassato = 0;
  const ripassa = async () => {
    if(ripasso || !conf || conf.scorri!=="animato" || conf.sezioni.length<2) return;
    const mio = ripasso = Date.now(), coperto = riposo.hidden ? el("div","","attesa") : null;
    if(coperto) document.body.append(coperto);
    const prima = conf.sezioni[0];
    const valido = () => ripasso===mio && !urgente && (coperto ? true : !riposo.hidden);
    for(const p of [...conf.sezioni.slice(1), prima]){
      if(!valido()) break;
      mostra(p);
      for(let n=0; n<25 && valido() && (n<6 || !pronta()); n++) await new Promise(r=>setTimeout(r,100));
      if(valido()) fotografa();
    }
    if(!urgente && pagina!==prima) mostra(prima);
    if(coperto) coperto.remove();
    ripasso = 0; ripassato = Date.now();
  };
  const regola = () => {
    if(!conf) return;
    const fermo = (Date.now()-ultimoTocco)/1000;
    const spento = !conf.attivo ? true : urgente ? false : notte && fermo>60;
    buio.hidden = !spento;
    buio.textContent = conf.attivo ? "" : "Schermo spento dal pannello";
    if(urgente || spento || conf.fermo!=="orologio") riposo.hidden = true;
    if(spento || urgente) return;
    if(conf.fermo==="orologio"){
      if(riposo.hidden && fermo>=conf.secondi){lascia(); scopriPagina(); chiudiFinestre(); mostra(conf.sezioni[0]); scrollTo(0,0); vaiStanze(0); riposo.hidden = false}
      if(!riposo.hidden){orologio(); if(Date.now()-ripassato>120000) ripassa()}
      return;
    }
    if(fermo<conf.secondi) return;
    if(conf.fermo==="prima" && pagina!==conf.sezioni[0]){chiudiFinestre(); mostra(conf.sezioni[0])}
    else if(conf.fermo==="gira" && !document.querySelector("dialog[open]") && Date.now()-ultimoGiro>=conf.secondi*1000){
      ultimoGiro = Date.now();
      mostra(conf.sezioni[(conf.sezioni.indexOf(pagina)+1)%conf.sezioni.length]);
    }
  };
  const senti = async () => {
    try{
      const risposta = await fetch("/api/schermo?l="+innerWidth+"&a="+innerHeight+(toccato?"&t=1":""),{cache:"no-store"});
      if(risposta.status===401){location.href = "/accesso"; return}
      const j = await risposta.json();
      if(versione && j.versione!==versione){location.reload(); return}      // Raptor Hub aggiornato
      const nellaApp = document.documentElement.hasAttribute("data-app");
      versione = j.versione; conf = j.conf; notte = j.notte; gradi = j.temperature||[];
      if(!Object.keys(inCorso).length) stanze = arrivate(j.stanze||[]);
      if((j.foto||[]).join()!==scatti.join()){scatti = j.foto||[]; quale = -1}
      misura();
      disegnaBarra();
      document.documentElement.dataset.tema = j.tema;
      if(nellaApp && j.termo) document.documentElement.dataset.termo = j.termo;
      if(j.colonne && document.documentElement.dataset.colonne!==j.colonne){document.documentElement.dataset.colonne = j.colonne; impagina()}
      if(j.urgente && !urgente){ripasso = 0; lascia(); scopriPagina(); chiudiFinestre(); buio.hidden = true; riposo.hidden = true}
      urgente = j.urgente;
      if(urgente && pagina!=="allarme") mostra("allarme");
      if(!ripassato && !urgente){ripassato = 1; ripassa()}
      // una ripulita al giorno, di notte, quando nessuno lo usa
      const ora = new Date();
      if(ora.getHours()===4 && ora.getDate()!==ricaricato && Date.now()-ultimoTocco>300000 && !urgente) location.reload();
    }catch(e){}
    setTimeout(senti,3000);
  };
  const STRETTI = "#barra-tocco button span:last-child, #zone .zona .modi .btn, #zone .zona .azioni .btn, #generale .btn, #generale .seg button";
  const entra = e => {
    const tasto = e.closest("button");
    if(!tasto || !tasto.clientWidth) return;
    if(e.style.fontSize) e.style.fontSize = "";
    const giro = document.createRange(); giro.selectNodeContents(e);
    const largo = () => giro.getBoundingClientRect().width, posto = tasto.getBoundingClientRect().width - 8*scala;
    let corpo = parseFloat(getComputedStyle(e).fontSize);
    while(corpo>7 && largo()>posto){corpo -= .5; e.style.fontSize = corpo+"px"}
  };
  let daAdattare = 0;
  const adatta = () => {if(!daAdattare) daAdattare = requestAnimationFrame(()=>{daAdattare = 0; for(const e of document.querySelectorAll(STRETTI)) entra(e)})};
  const guarda = new MutationObserver(adatta);
  for(const x of [vista, barra]) guarda.observe(x, {childList:true, subtree:true, characterData:true});
  addEventListener("resize", adatta);
  if(document.fonts) document.fonts.ready.then(adatta);
  misura();
  setInterval(regola,1000);
  setInterval(adatta,3000);
  senti();
})();
</script>"""


APP_SCHERMO = r"""<style>
 @media (max-height:520px) and (orientation:landscape){
  html[data-app] main{padding-top:4px!important;padding-bottom:58px!important} html[data-app] main header{display:none!important}
  html[data-app] #barra-tocco{padding:3px 62px 3px 8px!important} html[data-app] #barra-tocco button{min-height:46px;height:46px}
  html[data-app] #rotella{width:46px;height:46px;top:auto;bottom:3px;right:8px}
  html[data-app] #generale .riquadro{padding:4px 12px}
  html[data-app] #generale .btn,html[data-app] #generale .seg button{min-height:40px}
  html[data-app] #zone-riquadro{margin:4px 0}
  html[data-app][data-colonne] #zone>.zona,html[data-app][data-colonne] #zone.tante>.zona{flex:0 0 calc((100% - 34px)/3);min-width:0}
  html[data-app] #zone .zona{gap:2px;padding:6px} html[data-app] #zone .zona .capo{min-height:36px;gap:0}
  html[data-app] #zone .manopola{max-width:136px}
  html[data-app] #zone .zona .muto,html[data-app] #zone .zona .manopola~.stato-d,html[data-app] #zone .zona .manopola~div>.stato-d,html[data-app] #zone .zona .piede{display:none}
  html[data-app] #zone .frecce .btn{width:38px;height:38px;min-width:38px;min-height:38px}
  html[data-app] #zone .zona .modi .btn{min-height:36px}
 }
 @media (max-height:380px) and (orientation:landscape){
  html[data-app] #zone .manopola{max-width:112px} html[data-app] #zone .zona .capo{min-height:30px}
  html[data-app] #zone .frecce .btn{width:34px;height:34px;min-width:34px;min-height:34px;font-size:22px}
  html[data-app] #generale .btn,html[data-app] #generale .seg button{min-height:36px}
 }
 @media (min-height:521px) and (max-height:640px) and (orientation:landscape){
  html[data-app] #zone .manopola{max-width:170px}
  html[data-app] #zone .zona .muto,html[data-app] #zone .zona .piede{display:none}
  html[data-app] #zone .zona{gap:3px;padding:8px} html[data-app] #zone .zona .capo{min-height:44px}
  html[data-app] #zone .frecce .btn{width:46px;height:46px;min-width:46px;min-height:46px}
 }
 @media (max-width:720px) and (orientation:portrait){html[data-app] #rotella{position:absolute}}      /* scorre con l'intestazione, non copre le schede */
 dialog.menu-app{width:min(340px,92vw);text-align:center} dialog.menu-app .btn{display:block;width:100%;margin:10px 0 0;min-height:56px}
 #persa{position:fixed;left:50%;bottom:92px;transform:translateX(-50%);z-index:120;width:max-content;max-width:92vw;padding:12px 18px;border-radius:14px;background:#5a1620;color:#fff;font-weight:700;text-align:center}
 #persa[hidden]{display:none}
</style>
<script>
(()=>{
  // la rotellina: il pannello completo oppure le scelte dell'app (indirizzo, schermo acceso, screensaver)
  document.getElementById("rotella").onclick = () => {
    const d = el("dialog","","menu-app");
    const chiudi = () => {d.close(); d.remove()};
    const no = bottone("Annulla","",chiudi); no.dataset.annulla = "1";
    d.append(el("h3","Raptor Hub"), bottone("Pannello completo","giallo",()=>{location.href = "/"}),
      bottone("Impostazioni dell'app","",()=>{chiudi(); location.href = "raptorapp://impostazioni"}), no);
    d.addEventListener("cancel", e=>{e.preventDefault(); chiudi()});
    document.body.append(d); d.showModal();
  };
  // senza risposta si dice subito: i dati sullo schermo potrebbero essere vecchi
  const persa = el("div","La Raspberry non risponde: controlla il Wi-Fi di casa o Tailscale"); persa.id = "persa"; persa.hidden = true; persa.setAttribute("role","alert");
  document.body.append(persa);
  let mancate = 0;
  const prova = async () => {
    const stop = new AbortController(), tempo = setTimeout(()=>stop.abort(), 6000);
    try{ await fetch("/api/schermo",{cache:"no-store", signal:stop.signal}); mancate = 0 }catch(e){ mancate++ }
    clearTimeout(tempo); persa.hidden = mancate<2;
    setTimeout(prova, 5000);
  };
  prova();
})();
</script>"""


APP_PANNELLO = r"""<style>
 #allo-schermo-app{position:fixed;left:12px;bottom:12px;z-index:60;display:flex;align-items:center;min-height:48px;padding:0 18px;border-radius:24px;border:2px solid var(--accento);background:var(--card);color:var(--testo);font-weight:800;text-decoration:none;box-shadow:0 8px 24px #0006}
</style>
<script>
(()=>{
  if(location.pathname==="/accesso") return;
  const a = document.createElement("a"); a.id = "allo-schermo-app"; a.href = "/schermo"; a.textContent = "← Schermo";
  document.body.append(a);
})();
</script>"""


DENTRO_EXTRA = r"""<style>
 html[data-dentro],html[data-dentro] *{cursor:none!important;scrollbar-width:none;-webkit-user-select:none;user-select:none;-webkit-tap-highlight-color:transparent}
 html[data-dentro].topo,html[data-dentro].topo *{cursor:default!important} html[data-dentro].topo button{cursor:pointer!important}
 html[data-dentro] header{padding-right:190px}
 #allo-schermo{position:fixed;top:10px;z-index:60;display:flex;align-items:center;gap:8px;min-height:52px;width:auto;margin:0;padding:0 18px;border-radius:14px;border:2px solid var(--accento);background:var(--card);color:var(--testo);font:800 16px Inter,"Segoe UI",system-ui,sans-serif;text-transform:none}
 #avviso-monitor{position:fixed;left:50%;bottom:24px;transform:translateX(-50%);z-index:200;max-width:90vw;padding:14px 20px;border-radius:12px;background:var(--card);color:var(--testo);border:2px solid var(--accento);font-weight:800;text-align:center}
 dialog#tastiera{width:min(900px,98vw);max-width:98vw;max-height:98vh;margin:auto auto 6px;padding:10px;border-radius:14px;border:2px solid var(--accento);background:var(--card);color:var(--testo)}
 dialog#tastiera .cosa{font-size:12px;font-weight:800;color:var(--muto2);text-transform:uppercase;overflow:hidden;white-space:nowrap;text-overflow:ellipsis}
 dialog#tastiera .riga-testo{display:flex;gap:8px;margin:6px 0 8px}
 dialog#tastiera .scritto{flex:1;min-width:0;min-height:48px;display:flex;align-items:center;padding:0 12px;border-radius:9px;border:1px solid var(--bordo-btn);background:var(--campo);font-size:24px;font-weight:700;white-space:pre;overflow:hidden;justify-content:flex-end}
 dialog#tastiera .fila-t{display:flex;gap:5px;margin-bottom:5px}
 dialog#tastiera button{flex:1;min-width:0;width:auto;margin:0;min-height:clamp(38px,7.5vh,58px);padding:0;border-radius:9px;border:1px solid var(--bordo-btn);background:var(--btn);color:var(--testo);font:700 21px Inter,"Segoe UI",system-ui,sans-serif;text-transform:none;touch-action:manipulation}
 dialog#tastiera button.largo{flex:2} dialog#tastiera button.spazio{flex:5}
 dialog#tastiera button.ok{flex:2;border:0;background:linear-gradient(#ffd63a,#f0b90d);color:#14110a}
 dialog#tastiera button.acceso{border-color:var(--accento);color:var(--accento)}
 dialog#tastiera .riga-testo button{flex:none;width:96px;font-size:15px}
 dialog#tastiera.numeri{width:min(420px,96vw);margin:auto}
</style>
<script>
//__CLICK__
(()=>{
  const radice = document.documentElement, accesso = location.pathname==="/accesso";
  radice.setAttribute("data-dentro","");
  const nodo = (tipo, testo, classe) => {const e = document.createElement(tipo); if(testo) e.textContent = testo; if(classe) e.className = classe; return e};
  const tasto = (testo, azione, classe) => {const b = nodo("button",testo,classe); b.type = "button"; b.onclick = azione; return b};
  // tornare allo schermo (chiude anche l'accesso: per rientrare serve di nuovo la password)
  const torna = () => location.replace("/schermo");
  const via = tasto(accesso ? "← Torna allo schermo" : "← Schermo", torna); via.id = "allo-schermo";
  via.style[accesso ? "left" : "right"] = "10px";
  document.body.append(via);
  let spariscono = null;
  const avviso = testo => {
    document.getElementById("avviso-monitor")?.remove();
    const d = nodo("div",testo); d.id = "avviso-monitor"; d.setAttribute("role","status");
    (document.querySelector("dialog[open]") || document.body).append(d);
    clearTimeout(spariscono); spariscono = setTimeout(()=>d.remove(), 4000);
  };
  // sul monitor non si aprono altre finestre ne la scelta dei file: non si saprebbe come chiuderle
  window.open = () => {avviso("Questo si apre da telefono o computer"); return null};
  addEventListener("click", e=>{
    const t = e.target instanceof Element ? e.target : null; if(!t) return;
    const esterno = t.closest("a[target=_blank],a[href^='http']");
    if(esterno || t.matches("input[type=file]")){e.preventDefault(); e.stopImmediatePropagation(); avviso(esterno ? "Questo si apre da telefono o computer" : "I file si caricano da telefono o computer")}
  }, true);
  addEventListener("contextmenu", e=>e.preventDefault());

  // ---- tastiera a schermo
  const SCRIVIBILI = ["","text","password","search","email","url","tel","number","time","date"];
  let aperta = false;
  const tastiera = campo => {
    if(aperta) return;
    aperta = true;
    const tipo = campo.tagName==="TEXTAREA" ? "textarea" : (campo.getAttribute("type")||"").toLowerCase();
    const numeri = ["number","time","date"].includes(tipo) || ["numeric","decimal"].includes(campo.inputMode);
    const coperto = tipo==="password" || ["disc","circle","square"].includes(getComputedStyle(campo).getPropertyValue("-webkit-text-security"));
    const limite = tipo==="time" ? 4 : tipo==="date" ? 8 : campo.maxLength>0 ? campo.maxLength : 500;
    let v = campo.value;
    if(tipo==="time") v = v.replace(":","");
    if(tipo==="date") v = v ? v.slice(8,10)+v.slice(5,7)+v.slice(0,4) : "";
    let daCapo = tipo==="time" || tipo==="date" || tipo==="number";     // il primo tasto sostituisce il valore di prima
    let vedi = !coperto, maiuscole = false, simboli = false;
    const d = nodo("dialog"); d.id = "tastiera"; if(numeri) d.className = "numeri";
    const etichetta = campo.labels && campo.labels[0];
    const nome = (etichetta && [...etichetta.childNodes].filter(n=>n.nodeType===3 || n.nodeName==="SPAN").map(n=>n.textContent).join(" ").trim())
      || campo.getAttribute("aria-label") || campo.placeholder || "Scrivi";
    const scritto = nodo("div","","scritto"), riga = nodo("div","","riga-testo"), tasti = nodo("div");
    const mostrato = () => tipo==="time" ? (v.length>2 ? v.slice(0,-2)+":"+v.slice(-2) : v) : tipo==="date" ? [v.slice(0,2),v.slice(2,4),v.slice(4)].filter(x=>x).join("/")
      : vedi ? v : "●".repeat(v.length);
    const aggiorna = () => {scritto.textContent = mostrato()};
    const batti = c => {if(daCapo){v = ""; daCapo = false} if(v.length<limite) v += c; if(maiuscole){maiuscole = false; disegna()} aggiorna()};
    const cancella = () => {daCapo = false; v = v.slice(0,-1); aggiorna()};
    const chiudi = () => {d.close(); d.remove(); aperta = false};
    const conferma = () => {
      let nuovo = v;
      if(tipo==="time" && v){
        const x = v.padStart(4,"0");
        if(v.length<3 || +x.slice(0,2)>23 || +x.slice(2)>59){avviso("Scrivi l'ora con quattro cifre, per esempio 0730"); return}
        nuovo = x.slice(0,2)+":"+x.slice(2);
      }
      if(tipo==="date" && v){
        if(v.length!==8){avviso("Scrivi la data così: giorno, mese, anno (8 cifre)"); return}
        nuovo = v.slice(4)+"-"+v.slice(2,4)+"-"+v.slice(0,2);
      }
      if(tipo==="number") nuovo = v.replace(",",".");
      chiudi();
      campo.value = nuovo;
      campo.dispatchEvent(new Event("input",{bubbles:true})); campo.dispatchEvent(new Event("change",{bubbles:true}));
    };
    const fila = (...x) => {const f = nodo("div","","fila-t"); f.append(...x); return f};
    const lettere = x => [...x].map(c=>{const l = maiuscole ? c.toUpperCase() : c; return tasto(l, ()=>batti(l))});
    const disegna = () => {
      if(numeri){
        const extra = tipo==="number" ? tasto(",",()=>batti(",")) : tasto("C",()=>{v = ""; aggiorna()});
        tasti.replaceChildren(...["123","456","789"].map(r=>fila(...lettere(r))), fila(extra, tasto("0",()=>batti("0")), tasto("⌫",cancella)),
          fila(tasto("Annulla",chiudi), ...(tipo==="number" ? [tasto("-",()=>batti("-"))] : []), tasto("OK",conferma,"ok")));
        return;
      }
      const righe = simboli ? ["1234567890","!?@#$%&*()","-_=+[]{};:","'\",.<>/\\|"] : ["1234567890","qwertyuiop","asdfghjkl","zxcvbnm"];
      const ultima = lettere(righe[3]);
      if(!simboli) ultima.unshift(tasto("⇧",()=>{maiuscole = !maiuscole; disegna()},"largo"+(maiuscole?" acceso":"")));
      ultima.push(tasto("⌫",cancella,"largo"));
      tasti.replaceChildren(fila(...lettere(righe[0])), fila(...lettere(righe[1])), fila(...lettere(righe[2]), ...(simboli?[]:lettere("àè"))), fila(...ultima),
        fila(tasto(simboli?"abc":"#+=",()=>{simboli = !simboli; disegna()},"largo"), tasto("@",()=>batti("@")), tasto("spazio",()=>batti(" "),"spazio"),
          tasto(".",()=>batti(".")), ...(simboli ? [..."€ìòù"].map(c=>tasto(c,()=>batti(c))) : []), tasto("Annulla",chiudi,"largo"), tasto("OK",conferma,"ok")));
    };
    riga.append(scritto);
    if(coperto) riga.append(tasto("Mostra", e=>{vedi = !vedi; e.currentTarget.textContent = vedi ? "Nascondi" : "Mostra"; aggiorna()}));
    riga.append(tasto("Cancella", ()=>{v = ""; daCapo = false; aggiorna()}));
    d.append(nodo("div",nome.slice(0,80),"cosa"), riga, tasti);
    d.addEventListener("cancel", e=>{e.preventDefault(); chiudi()});
    d.addEventListener("keydown", e=>{
      if(e.ctrlKey || e.metaKey || e.altKey) return;
      if(e.key==="Enter"){e.preventDefault(); conferma()}
      else if(e.key==="Backspace"){e.preventDefault(); cancella()}
      else if(e.key.length===1){e.preventDefault(); batti(e.key)}
    });
    disegna(); aggiorna(); document.body.append(d); d.showModal();
  };
  addEventListener("click", e=>{
    const c = e.target;
    if(!(c instanceof HTMLTextAreaElement || c instanceof HTMLInputElement && SCRIVIBILI.includes((c.getAttribute("type")||"").toLowerCase()))) return;
    if(c.disabled || c.readOnly) return;
    e.preventDefault(); c.blur(); tastiera(c);
  }, true);

  // ---- mouse, grandezza e uscita automatica, come sullo schermo
  let ultimo = Date.now(), conf = null, puntatore = "", viaTopo = null;
  raptorClick.ascolta(()=>conf);
  const topo = e => {
    if(e.pointerType) puntatore = e.pointerType;
    const delMouse = e.type==="wheel" || (e.pointerType ? e.pointerType==="mouse" : e.type.startsWith("mouse") && puntatore==="mouse");
    if(!delMouse){ultimo = Date.now(); if(e.type==="pointerdown") radice.classList.remove("topo"); return}
    if(conf && conf.mouse===false){e.preventDefault(); e.stopImmediatePropagation(); radice.classList.remove("topo"); return}
    ultimo = Date.now();
    if(e.type==="pointermove" || e.type==="pointerdown"){radice.classList.add("topo"); clearTimeout(viaTopo); viaTopo = setTimeout(()=>radice.classList.remove("topo"), 5000)}
  };
  for(const tipo of ["pointerover","pointerenter","pointerdown","pointerup","pointermove","mouseover","mousedown","mouseup","mousemove","click","dblclick","auxclick","contextmenu","wheel"])
    addEventListener(tipo, topo, {capture:true, passive:false});
  for(const tipo of ["touchstart","touchmove","keydown","scroll"]) addEventListener(tipo, ()=>{ultimo = Date.now()}, {capture:true, passive:true});
  let urgente = false;
  const senti = async () => {
    try{
      const j = await (await fetch("/api/schermo?l="+innerWidth+"&a="+innerHeight,{cache:"no-store"})).json();
      conf = j.conf; urgente = j.urgente;
      radice.style.zoom = conf.grandezza==="auto" ? (innerWidth>=1900 ? 1.25 : 1) : +conf.grandezza;
    }catch(e){}
    setTimeout(senti,3000);
  };
  senti();
  setInterval(()=>{
    const fermo = (Date.now()-ultimo)/1000;
    // lasciato aperto si richiude da solo: dopo 2 minuti (1 alla richiesta della password), prima se suona l'allarme
    if(fermo > (accesso ? 60 : 120) || urgente && fermo>15) torna();
  }, 1000);
})();
</script>"""


@app.get("/api/novita")
def api_novita():
    """Cosa e cambiato in ogni versione: resta consultabile anche dopo aver aggiornato."""
    return {"attuale": VERSIONE, "versioni": [
        {"versione": v, "voci": sorted(({"tipo": t, "testo": x} for t, x in righe), key=lambda r: TIPI_NOVITA.index(r["tipo"]))}
        for v, righe in NOVITA]}


@app.get("/api/manutenzione")
def api_manutenzione():
    return {"abilitato": AIUTANTE.exists(), "pronto": aiutante_aggiornato(3), "riavvio": aiutante_aggiornato(5),
            "accensione": file_sistema("/proc/sys/kernel/random/boot_id")}     # cambia a ogni avvio


@app.post("/api/sistema/riavvia")
def api_riavvia(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if not aiutante_aggiornato(5):
        raise HTTPException(409, "Prima rilancia abilita-sistema.sh (vedi le istruzioni nella pagina)")
    spegnimento.set()
    try:
        regola_termostato()          # come allo spegnimento: nessun rele del riscaldamento resta chiuso
        time.sleep(2)
        sistema("riavvia")
    except Exception:
        spegnimento.clear()
        raise
    return {"ok": True}


@app.post("/api/sistema/spegni")
def api_spegni(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if not aiutante_aggiornato(3):
        raise HTTPException(409, "Prima rilancia abilita-sistema.sh (vedi le istruzioni nella pagina)")
    spegnimento.set()
    try:
        regola_termostato()          # spegne caldaia, valvole e fan coil comandati dal termostato
        time.sleep(2)                # il tempo di far arrivare i comandi
        sistema("spegni")
    except Exception:
        spegnimento.clear()
        raise
    return {"ok": True}


def vpn_stato():
    """Come sta Tailscale (leggere lo stato non richiede diritti da amministratore)."""
    info = {"abilitato": AIUTANTE.exists(), "pronto": aiutante_aggiornato(4), "installato": bool(shutil.which("tailscale")),
            "installando": leggi_comando("systemctl", "show", "-p", "ActiveState", "--value", "casahub-vpn-installa")
                           in ("active", "activating"),
            "nota": leggi_json(Path("/run/casahub-vpn.json"), {}), "stato": "", "ip": "", "nome": "", "accesso": ""}
    if not info["installato"]:
        return info
    try:
        r = subprocess.run(["tailscale", "status", "--json"], capture_output=True, text=True, timeout=10)
        dati = json.loads(r.stdout)
    except (OSError, ValueError, subprocess.SubprocessError):
        return info
    io = dati.get("Self") or {}
    indirizzi = dati.get("TailscaleIPs") or io.get("TailscaleIPs") or []
    accesso = dati.get("AuthURL") or ""
    info.update(stato=dati.get("BackendState") or "",
                ip=next((x for x in indirizzi if "." in x), ""),
                nome=(io.get("DNSName") or "").rstrip("."),
                accesso=accesso if accesso.startswith("https://login.tailscale.com/") else "")
    return info


@app.get("/api/vpn")
def api_vpn():
    return vpn_stato()


@app.post("/api/vpn/{comando}")
def api_vpn_comando(comando: str, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if comando not in ("installa", "su", "giu", "esci"):
        raise HTTPException(404, "comando sconosciuto")
    if not aiutante_aggiornato(4):
        raise HTTPException(409, "Prima rilancia abilita-sistema.sh (vedi le istruzioni nella pagina)")
    sistema("vpn-" + comando)
    return {"ok": True}


@app.get("/api/ora")
def api_ora():
    server, ogni = "", 0
    for riga in file_sistema("/etc/systemd/timesyncd.conf.d/casahub.conf").splitlines():
        chiave, _, valore = riga.partition("=")
        if chiave == "NTP":
            server = valore
        elif chiave == "PollIntervalMaxSec" and valore.isdigit():
            ogni = int(valore) // 60
    try:                        # systemd tocca questo file a ogni sincronizzazione riuscita
        ultima = os.path.getmtime("/run/systemd/timesync/synchronized")
    except OSError:
        ultima = None
    time.tzset()
    return {"abilitato": AIUTANTE.exists(), "aggiornato": aiutante_aggiornato(), "epoca": time.time(),
            "zona": leggi_comando("timedatectl", "show", "-p", "Timezone", "--value"),
            "sincronizzato": leggi_comando("timedatectl", "show", "-p", "NTPSynchronized", "--value") == "yes",
            "all_avvio": leggi_comando("systemctl", "is-enabled", "systemd-timesyncd") == "enabled",
            "ultima": ultima, "server": server, "ogni": ogni, "predefiniti": NTP_PREDEFINITI, "fusi": fusi_orari()}


@app.get("/api/luogo")
def api_luogo():
    return {"luogo": luogo(), "citta": sorted(CITTA), "sole": sole_del_giorno()}


@app.post("/api/luogo")
def api_cambia_luogo(x: Luogo, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if x.citta:
        if x.citta not in CITTA:
            raise HTTPException(400, "città sconosciuta")
        nuovo = {"nome": x.citta, "lat": CITTA[x.citta][0], "lon": CITTA[x.citta][1]}
    elif x.lat is not None and x.lon is not None and -66 <= x.lat <= 66 and -180 <= x.lon <= 180:
        nuovo = {"nome": "", "lat": round(x.lat, 4), "lon": round(x.lon, 4)}
    else:
        raise HTTPException(400, "scegli una città oppure scrivi latitudine e longitudine")
    FILE_LUOGO.write_text(json.dumps(nuovo, ensure_ascii=False), encoding="utf-8")
    return {"ok": True}


@app.post("/api/ora")
def api_cambia_ora(o: Orologio, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    server = [x for x in re.split("[ ,;]+", o.server) if x]
    if not server:
        raise HTTPException(400, "Scrivi almeno un server NTP")
    if o.ogni not in NTP_OGNI:
        raise HTTPException(400, "Intervallo non valido")
    if o.ogni and not aiutante_aggiornato():
        raise HTTPException(409, "Per scegliere l'intervallo rilancia una volta il nuovo abilita-sistema.sh")
    sistema("zona", o.zona)
    time.tzset()            # fasce orarie e automazioni usano subito la nuova ora
    sistema("ntp", *([f"--ogni={o.ogni}"] if o.ogni else []), *server)
    return {"ok": True}


@app.post("/api/ora/sincronizza")
def api_sincronizza_ora(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    sistema("ora-sincronizza")
    return {"ok": True}


@app.post("/api/automazioni")
def api_nuova_regola(n: Regola, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if not 0 <= n.ritardo <= 86400:
        raise HTTPException(400, "il ritardo va da 0 a 86400 secondi")
    with blocco:
        sensore = dispositivi.get(n.sensore)
        voci = condizioni(sensore, leggi_json(FILE_IP, {})) if sensore else []
        voce = next((v for v in voci if v["dp"] == n.dp), None)
        if n.sensore == "sole":
            if n.dp not in ("alba", "tramonto"):
                raise HTTPException(400, "scegli alba o tramonto")
            if not luogo():
                raise HTTPException(400, "prima scegli la città in Impostazioni, Data e ora")
            scarto = 0 if n.soglia is None else n.soglia
            if not -180 <= scarto <= 180:
                raise HTTPException(400, "al massimo 180 minuti prima o dopo")
            voce, scelta = {"tipo": "sole", "nome": ""}, ""
        if not voce:
            raise HTTPException(400, "scegli un dispositivo e una condizione disponibili")
        if voce["tipo"] != "sole":
            scelta = next((t for v, t in voce["opzioni"] if v == n.condizione), None)
            if not scelta:
                raise HTTPException(400, "condizione non valida")
        cond = {"tipo": voce["tipo"], "dp": n.dp}
        if voce["tipo"] == "sole":
            cond["scarto"] = int(scarto)
        elif voce["tipo"] == "numero":
            if n.soglia is None or not -1e9 < n.soglia < 1e9:
                raise HTTPException(400, "scrivi il valore di soglia")
            cond.update(op=n.condizione, valore=n.soglia, scala=voce["scala"])
            scelta += f" {n.soglia:g} {voce['unita']}"
        elif voce["tipo"] in ("testo", "tasto"):
            cond["valore"] = n.condizione
        else:
            cond["valore"] = n.condizione == "1"
        if not 1 <= len(n.azioni) <= 10:
            raise HTTPException(400, "scegli da 1 a 10 cose da fare")
        scelte_fatte = [(a.tipo, a.bersaglio, a.dp_azione, tuple(a.stanze), tuple(a.valvole)) for a in n.azioni]
        if len(set(scelte_fatte)) < len(scelte_fatte):
            raise HTTPException(400, "hai scelto due volte la stessa cosa da fare")
        solo_messaggio = any(a.tipo == "telegram" for a in n.azioni)
        telegram = n.avvisa or solo_messaggio
        if telegram and not leggi_json(FILE_TELEGRAM, {}).get("chat"):
            raise HTTPException(400, "configura prima Telegram in Impostazioni, Notifiche")
        if len(n.messaggio) > 500:
            raise HTTPException(400, "messaggio troppo lungo (massimo 500 caratteri)")
        azioni = [prepara_azione(a, n) for a in n.azioni]
        attesa = f", dopo {n.ritardo} secondi" if n.ritardo else ""
        # per porte e interruttori singoli basta il nome del dispositivo
        parte = "" if voce["nome"] in ("Apertura", "Interruttore", "Tasto") else f" ({voce['nome']})"
        quando = quando_sole(n.dp, cond["scarto"]) if voce["tipo"] == "sole" else f"{sensore.get('name', '')}{parte} {scelta}"
        descrizione = f"Quando {quando}{attesa}: " + ", ".join(a["testo"] for a in azioni)
        if n.avvisa and not solo_messaggio:
            descrizione += " e avvisa su Telegram"
        nome = n.nome.strip() or "Automazione"
        messaggio = (n.messaggio.strip() or f"{nome}: {quando}") if telegram else ""
        regola = {"id": uuid.uuid4().hex, "nome": nome, "messaggio": messaggio,
                  "sensore": n.sensore, "cond": cond, "ritardo": n.ritardo,
                  "azioni": azioni, "descrizione": descrizione, "attiva": True, "ultima": ""}
        if voce["tipo"] == "sole" and (istante_sole(cond, time.time()) or 0) <= time.time():
            regola["sole_fatto"] = datetime.date.today().isoformat()      # per oggi e passata: parte da domani
        if n.id:     # modifica: resta al suo posto, attiva o disattivata com'era
            posto = next((i for i, r in enumerate(automazioni) if r["id"] == n.id), None)
            if posto is None:
                raise HTTPException(404, "questa automazione non esiste piu")
            vecchia = automazioni[posto]
            regola.update(id=n.id, attiva=vecchia["attiva"], ultima=vecchia.get("ultima", ""))
            in_attesa.pop(n.id, None)     # un'azione in attesa con le impostazioni vecchie non parte
            automazioni[posto] = regola
        else:
            automazioni.append(regola)
        salva_automazioni()
    return {"ok": True}


@app.post("/api/automazioni/{ident}/{comando}")
def api_regola(ident: str, comando: str, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with blocco:
        r = next((r for r in automazioni if r["id"] == ident), None)
        if not r or comando not in ("attiva", "elimina", "prova"):
            raise HTTPException(404, "automazione sconosciuta")
        if comando == "attiva":
            r["attiva"] = not r["attiva"]
        elif comando == "elimina":
            automazioni.remove(r)
        in_attesa.pop(ident, None)
        salva_automazioni()
    if comando == "prova":
        esegui_regola(r)
    return {"ok": True}


@app.post("/api/scenari-tuya/elimina")
def api_elimina_scenario(scelta: Scenario, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with blocco:
        s = next((s for s in scenari_tuya if s["id"] == scelta.id), None)
    if not s:
        raise HTTPException(404, "scenario sconosciuto: premi Aggiorna elenco")
    try:
        r = apri_cloud().cloudrequest(f"/v1.0/homes/{s['casa']}/scenes/{s['id']}", action="DELETE")
        controlla_risposta(r)
        if r.get("result") is False:
            raise RuntimeError("scenario non eliminato")
    except Exception as e:
        raise HTTPException(502, f"Tuya ha risposto: {e}")
    with blocco:
        if s in scenari_tuya:
            scenari_tuya.remove(s)
        # le regole che lo avviavano non hanno piu nulla da fare
        for regola in automazioni:
            if any(a["tipo"] == "scenario" and a["id"] == s["id"] for a in azioni_di(regola)):
                regola["attiva"] = False
                regola["ultima"] = "disattivata: lo scenario e stato eliminato"
                in_attesa.pop(regola["id"], None)
        salva_automazioni()
    return {"messaggio": f"Scenario eliminato: {s['nome']}"}


class Ordine(BaseModel):
    ids: list[str]


@app.post("/api/ordine")
def api_ordine(o: Ordine, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with blocco:
        ids = list(dict.fromkeys(i for i in o.ids if i in dispositivi))
        FILE_ORDINE.write_text(json.dumps(ids), encoding="utf-8")
    return {"ok": True}


class Bersaglio(BaseModel):
    id: str


class NomiTasti(BaseModel):
    id: str
    nomi: dict[str, str]


@app.post("/api/dispositivo/tasti")
def api_nomi_tasti(n: NomiTasti, x_casa: str = Header(default="")):
    """I nomi dei tasti di una multipresa: li tiene Raptor Hub."""
    controlla_origine(x_casa)
    with blocco:
        d = dispositivi.get(n.id)
        if not d:
            raise HTTPException(404, "dispositivo non trovato")
        valori = stati.get(n.id, {}).get("dps", {})
        if any(not isinstance(valori.get(dp), bool) for dp in n.nomi):
            raise HTTPException(400, "questo tasto non c'è")
        tutti = leggi_json(FILE_TASTI, {})
        suoi = dict(tutti.get(n.id, {}))
        for dp, nome in n.nomi.items():
            nome = " ".join(nome.split())[:20]
            if nome:
                suoi[dp] = nome
            else:
                suoi.pop(dp, None)
        tutti[n.id] = suoi
        FILE_TASTI.write_text(json.dumps(tutti, indent=2), encoding="utf-8")
    return {"ok": True}


class Rinomina(BaseModel):
    id: str
    nome: str


@app.post("/api/dispositivo/nome")
def api_rinomina(r: Rinomina, x_casa: str = Header(default="")):
    """Cambia il nome di un dispositivo Zigbee: lo tiene Zigbee2MQTT."""
    controlla_origine(x_casa)
    nome = " ".join(r.nome.split())
    if not 1 <= len(nome) <= 40 or any(x in nome for x in "/#+") or nome.lower() == "bridge":
        raise HTTPException(400, "Scrivi un nome di massimo 40 caratteri, senza / # +")
    with blocco:
        d = dispositivi.get(r.id)
        if d and "shelly" in d:
            with shelly_blocco:
                righe = righe_shelly()
                righe[r.id]["name"] = d["name"] = nome
                FILE_SHELLY.write_text(json.dumps(list(righe.values())), encoding="utf-8")
            return {"ok": True}
        if not d or "z2m" not in d or r.id == COORDINATORE:
            raise HTTPException(400, "Il nome si cambia così solo per i dispositivi Zigbee della chiavetta")
        if any(i != r.id and x.get("name", "").lower() == nome.lower() for i, x in dispositivi.items()):
            raise HTTPException(400, "C'è già un dispositivo con questo nome")
        attuale, ieee = d["z2m"]["nome"], d["node_id"]
    if nome != attuale:
        try:
            ponte.mqtt.pubblica(Z2M + "bridge/request/device/rename", {"from": attuale, "to": nome})
        except OSError as e:
            raise HTTPException(502, str(e))
        for _ in range(60):     # Zigbee2MQTT conferma ripubblicando l'elenco
            if dispositivi.get(r.id, {}).get("z2m", {}).get("nome") == nome:
                break
            time.sleep(0.1)
        else:
            raise HTTPException(502, "Zigbee2MQTT non ha confermato il nuovo nome: riprova")
    with blocco:
        pairing["trovati"] = [dict(x, nome=nome) if x["id"] == ieee else x for x in pairing["trovati"]]
    return {"ok": True}


@app.post("/api/dispositivo/elimina")
def api_elimina_dispositivo(scelta: Bersaglio, x_casa: str = Header(default="")):
    """Rimuove il dispositivo dall'account Tuya (vale anche per l'app sul telefono)."""
    controlla_origine(x_casa)
    with blocco:
        d = dispositivi.get(scelta.id)
        if not d:
            raise HTTPException(404, "dispositivo sconosciuto")
        if "shelly" in d:
            with shelly_blocco:
                righe = righe_shelly()
                righe.pop(scelta.id, None)
                FILE_SHELLY.write_text(json.dumps(list(righe.values())), encoding="utf-8")
            collega_shelly()
            return {"ok": True, "messaggio": f"{d['name']} rimosso da Raptor Hub."}
        if "z2m" in d:
            if scelta.id == COORDINATORE:
                raise HTTPException(400, "La chiavetta si toglie da Zigbee2MQTT, non da qui")
            try:
                ponte.mqtt.pubblica(Z2M + "bridge/request/device/remove", {"id": d["node_id"], "force": True})
            except OSError as e:
                raise HTTPException(502, str(e))
            return {"messaggio": f"{d.get('name', '')} rimosso dalla chiavetta."}
        if scansione["in_corso"] or pairing["in_corso"]:
            raise HTTPException(409, "C'è un'operazione in corso: riprova tra poco")
        scansione.update(in_corso=True, tipo="", messaggio="Elimino il dispositivo...")
    nome = d.get("name", scelta.id)
    try:
        cloud = apri_cloud()
        controlla_risposta(cloud.cloudrequest(f"/v1.0/devices/{scelta.id}", action="DELETE"))
    except Exception as e:
        scansione.update(in_corso=False, messaggio="")
        raise HTTPException(502, f"Tuya non ha eliminato {nome}: {e}")
    try:
        elenco = [x for x in leggi_json(FILE_DISPOSITIVI, []) if x.get("id") != scelta.id]
        salva_elenco(elenco)
        # se era il dispositivo usato per accedere al cloud, ne serve un altro
        conf = leggi_json(FILE_CLOUD, {})
        if conf.get("apiDeviceID") == scelta.id:
            conf["apiDeviceID"] = next((x["id"] for x in elenco if not x.get("sub")), "scan")
            scrivi_riservato(FILE_CLOUD, conf)
        with blocco:
            for r in automazioni:
                if scelta.id in [r["sensore"]] + [a.get("id") for a in azioni_di(r)]:
                    r["attiva"] = False
                    in_attesa.pop(r["id"], None)
            salva_automazioni()
        avvia_connessioni()
    finally:
        scansione.update(in_corso=False, messaggio=f"{nome} eliminato dall'account Tuya.")
    return {"messaggio": f"{nome} eliminato."}


def leggi_versione(testo):
    m = re.search(r'^VERSIONE = "([\d.]+)"', testo, re.M)
    return m.group(1) if m else None


def numeri(versione):
    return tuple(int(n) for n in versione.split(".") if n)


def cerca_nuovo():
    """La versione piu nuova fra i casahub*.py della home (anche sopra quello in uso) e di aggiornamento."""
    trovati = []
    for cartella in (CARTELLA, CARTELLA_AGGIORNAMENTO):
        for f in cartella.glob("casahub*.py"):   # il browser puo chiamarlo "casahub (1).py"
            try:
                testo, ora = f.read_bytes(), f.stat().st_mtime
            except OSError:
                continue
            versione = leggi_versione(testo.decode("utf-8", "replace"))
            if versione and testo != SORGENTE and numeri(versione) >= numeri(VERSIONE):
                trovati.append((numeri(versione), ora, f, versione, testo))
    return max(trovati, key=lambda x: x[:2])[2:] if trovati else None


ARCHIVIO = "Federiko78/Raptor-HUB-Zigbee"     # il progetto su GitHub da cui arrivano gli aggiornamenti
# gli script che vanno accanto al programma, per chi li deve lanciare da PuTTY
SCRIPT_DA_GITHUB = ("abilita-sistema.sh", "installa-zigbee.sh")


def leggi_rete(indirizzo, accetta="*/*"):
    richiesta = urllib.request.Request(indirizzo, headers={"User-Agent": "RaptorHub", "Accept": accetta})
    with urllib.request.urlopen(richiesta, timeout=30) as risposta:
        dati = risposta.read(8_000_001)
    if len(dati) > 8_000_000:
        raise ValueError("file troppo grande")
    return dati


def scarica_da_github():
    """Se su GitHub c'e una versione piu nuova la mette in «aggiornamento», controllata. Ridice cosa non va."""
    try:
        try:        # tutti i file dalla stessa identica consegna, senza copie vecchie di passaggio
            consegna = leggi_rete(f"https://api.github.com/repos/{ARCHIVIO}/commits/main",
                                  "application/vnd.github.sha").decode().strip()
        except OSError:
            consegna = "main"
        if not re.fullmatch(r"[0-9a-f]{40}", consegna):
            consegna = "main"
        base = f"https://raw.githubusercontent.com/{ARCHIVIO}/{consegna}/"
        somme = dict(reversed(r.split(None, 1)) for r in leggi_rete(base + "SHA256SUMS").decode().splitlines() if r.strip())

        def controllato(nome):
            dati = leggi_rete(base + nome)
            if hashlib.sha256(dati).hexdigest() != somme.get(nome):
                raise ValueError(f"{nome} non corrisponde al suo controllo: riprova tra qualche minuto")
            return dati

        testo = controllato("casahub.py")
        versione = leggi_versione(testo.decode("utf-8", "replace"))
        if not versione:
            raise ValueError("il file su GitHub non ha un numero di versione")
        if numeri(versione) <= numeri(VERSIONE):
            return ""
        script = {nome: controllato(nome) for nome in SCRIPT_DA_GITHUB}
        CARTELLA_AGGIORNAMENTO.mkdir(exist_ok=True)
        for nome, dati in [*script.items()]:
            (CARTELLA / nome).write_bytes(dati)
        parziale = CARTELLA_AGGIORNAMENTO / ".scarico"
        parziale.write_bytes(testo)
        os.replace(parziale, CARTELLA_AGGIORNAMENTO / "casahub.py")
        return ""
    except urllib.error.HTTPError as e:
        return f"GitHub ha risposto con un errore ({e.code}): il progetto è ancora pubblico?"
    except OSError:
        return "GitHub non è raggiungibile: controlla la connessione a Internet"
    except ValueError as e:
        return str(e)[:200]


TIPI_NOVITA = ("nuovo", "migliorato", "corretto")


def leggi_novita(testo, da, a):
    """Le novita scritte nel file nuovo, per tutte le versioni dopo quella in uso."""
    try:
        blocco_novita = re.search(r"^NOVITA = (\[.*?^\])", testo.replace("\r\n", "\n"), re.M | re.S)
        voci = ast.literal_eval(blocco_novita.group(1)) if blocco_novita else []
        scelte = [r for v, r in voci if numeri(da) < numeri(v) <= numeri(a)]
        if da == a:                  # stesso numero, file diverso
            scelte = [r for v, r in voci if v == a]
        righe = [{"tipo": t, "testo": str(x)[:200]} for gruppo in scelte for t, x in gruppo if t in TIPI_NOVITA]
    except Exception:                # un elenco scritto male non deve bloccare l'aggiornamento
        return []
    return sorted(righe, key=lambda r: TIPI_NOVITA.index(r["tipo"]))[:40]


@app.get("/api/aggiornamento")
def api_aggiornamento(cerca: int = 0):
    problema = scarica_da_github() if cerca else ""
    nuovo = cerca_nuovo()
    return {"rete": problema, "attuale": VERSIONE, "nuova": nuovo[1] if nuovo else None,
            "file": str(nuovo[0]) if nuovo else "", "cartella": str(CARTELLA),
            "novita": leggi_novita(nuovo[2].decode("utf-8", "replace"), VERSIONE, nuovo[1]) if nuovo else []}


def riavvia():
    print("Riavvio del pannello...", flush=True)
    os.execv(sys.executable, [sys.executable, str(PROGRAMMA)])


@app.post("/api/aggiornamento/installa")
def api_installa(x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    nuovo = cerca_nuovo()
    if not nuovo:
        raise HTTPException(404, "Nessuna versione nuova trovata")
    origine, versione, testo = nuovo
    prova = CARTELLA / ".prova_casahub.py"
    prova.write_bytes(testo)
    try:
        # prima di sostituire il programma controlla che il nuovo si carichi senza errori
        esito = subprocess.run(
            [sys.executable, "-c", "import runpy,sys; m=runpy.run_path(sys.argv[1], run_name='verifica'); m['app']",
             str(prova)], capture_output=True, text=True, timeout=120, cwd=CARTELLA)
        if esito.returncode:
            if origine == PROGRAMMA:      # era stato copiato sopra: rimette quello che funziona
                PROGRAMMA.write_bytes(SORGENTE)
            raise HTTPException(400, "Il file nuovo ha un errore, non l'ho installato: "
                                + (esito.stderr.strip().splitlines() or ["?"])[-1][:200])
        PROGRAMMA.with_name(PROGRAMMA.name + ".bak").write_bytes(SORGENTE)
        os.replace(prova, PROGRAMMA)
    except subprocess.TimeoutExpired:
        raise HTTPException(400, "Controllo del file nuovo troppo lento: riprova")
    finally:
        prova.unlink(missing_ok=True)
    threading.Timer(1.5, riavvia).start()   # il tempo di rispondere al browser
    return {"versione": versione}


# ---------------------------------------------------------------- backup e ripristino
CARTELLA_BACKUP = CARTELLA / "backup"
CARTELLA_RIPRISTINO = CARTELLA / "ripristino"     # i file da rimettere al posto loro al prossimo avvio
CARTELLA_Z2M = Path("/opt/zigbee2mqtt/data")
Z2M_FILE = ("configuration.yaml", "database.db", "state.json", "coordinator_backup.json", "devices.yaml", "groups.yaml")
INIZIO_BACKUP = b"CASAHUB1\n"
NOME_BACKUP = r"casahub-backup-[0-9A-Za-z_.-]{1,60}\.chb"
MASSIMO_BACKUP = 50_000_000
QUANTI_BACKUP = 10
backup_blocco = threading.Lock()


def file_di_stato():
    """I file di Raptor Hub che tengono scelte, nomi, orari, consumi e chiavi: tutti quelli dichiarati FILE_..."""
    return {v.name: v for k, v in globals().items() if k.startswith("FILE_") and isinstance(v, Path) and v.parent == CARTELLA}


def leggi_intero(f):
    """Il contenuto di un file; un .json letto mentre lo stanno scrivendo si rilegge."""
    for _ in range(5):
        dati = f.read_bytes()
        if f.suffix != ".json":
            break
        try:
            json.loads(dati)
            break
        except ValueError:
            time.sleep(0.2)
    return dati


def contenuto_backup():
    buf, zigbee = io.BytesIO(), False
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        for nome, f in sorted(file_di_stato().items()):
            if f == FILE_CONSUMI or not f.is_file():
                continue
            z.writestr("casahub/" + nome, leggi_intero(f))
        if FILE_CONSUMI.is_file():           # il database si copia con il suo comando, anche mentre scrive
            copia = CARTELLA / ".consumi-backup.db"
            try:
                with contextlib.closing(sqlite3.connect(FILE_CONSUMI, timeout=15)) as origine, \
                        contextlib.closing(sqlite3.connect(copia)) as arrivo:
                    origine.backup(arrivo)
                z.writestr("casahub/" + FILE_CONSUMI.name, copia.read_bytes())
            finally:
                copia.unlink(missing_ok=True)
        if EVENTI.is_dir():
            for f in sorted(EVENTI.iterdir()):
                if f.is_file():
                    z.writestr("eventi/" + f.name, f.read_bytes())
        for nome in Z2M_FILE:
            try:
                z.writestr("zigbee/" + nome, (CARTELLA_Z2M / nome).read_bytes())
                zigbee = True
            except OSError:
                pass
    return buf.getvalue(), zigbee


def chiave_backup(password, sale):
    return hashlib.scrypt(password.encode(), salt=sale, n=2 ** 14, r=8, p=1, dklen=32)


def crea_backup(password, coda=""):
    """Fa il backup cifrato, lo mette nella cartella backup e ne restituisce il nome."""
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    dati, zigbee = contenuto_backup()
    sale, nonce = secrets.token_bytes(16), secrets.token_bytes(12)
    testa = INIZIO_BACKUP + json.dumps({"versione": VERSIONE, "data": time.strftime("%Y-%m-%d %H:%M"), "nome": nome_pannello(),
                                        "zigbee": zigbee, "sale": sale.hex(), "nonce": nonce.hex()}).encode() + b"\n"
    nome = f"casahub-backup-{coda}{time.strftime('%Y-%m-%d-%H%M%S')}.chb"
    scrivi_privato(CARTELLA_BACKUP / nome, testa + AESGCM(chiave_backup(password, sale)).encrypt(nonce, dati, testa))
    for vecchio in sorted(CARTELLA_BACKUP.glob("casahub-backup-*.chb"), key=lambda f: f.stat().st_mtime)[:-QUANTI_BACKUP]:
        vecchio.unlink(missing_ok=True)
    return nome


def scrivi_privato(percorso, dati):
    """Scrive un file intero, leggibile solo dal proprio utente."""
    percorso.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    prova = percorso.with_name("." + percorso.name + ".parziale")
    with os.fdopen(os.open(prova, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600), "wb") as f:
        f.write(dati)
    os.replace(prova, percorso)


def testa_backup(dati):
    """L'intestazione leggibile (versione, data) e dove finisce. ValueError se non e un backup."""
    if not dati.startswith(INIZIO_BACKUP):
        raise ValueError("non è un backup di Raptor Hub")
    fine = dati.index(b"\n", len(INIZIO_BACKUP)) + 1
    return json.loads(dati[len(INIZIO_BACKUP):fine]), fine


def apri_backup(dati, password):
    """I file contenuti, come {cartella/nome: contenuto}."""
    from cryptography.exceptions import InvalidTag
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    try:
        testa, fine = testa_backup(dati)
        chiave = chiave_backup(password, bytes.fromhex(testa["sale"]))
        chiaro = AESGCM(chiave).decrypt(bytes.fromhex(testa["nonce"]), dati[fine:], dati[:fine])
        with zipfile.ZipFile(io.BytesIO(chiaro)) as z:
            return {n: z.read(n) for n in z.namelist()}
    except InvalidTag:
        raise HTTPException(403, "Password sbagliata, oppure il file è rovinato")
    except (ValueError, KeyError, TypeError, zipfile.BadZipFile):
        raise HTTPException(400, "Questo file non è un backup di Raptor Hub")


def usb(*argomenti, dati=None):
    """Le operazioni sulla chiavetta USB le fa l'aiutante, che e l'unico a poterla collegare."""
    if not aiutante_aggiornato(7):
        raise HTTPException(409, "Per la chiavetta USB rilancia una volta il nuovo abilita-sistema.sh (istruzioni qui sotto)")
    try:
        r = subprocess.run(["sudo", "-n", str(AIUTANTE), *argomenti], input=dati, capture_output=True, timeout=90)
    except (OSError, subprocess.SubprocessError) as e:
        raise HTTPException(502, f"Chiavetta non raggiungibile: {e}")
    if r.returncode:
        raise HTTPException(409, r.stderr.decode(errors="replace").strip()[-200:] or "Chiavetta non leggibile")
    return r.stdout


def file_backup(nome):
    f = CARTELLA_BACKUP / nome
    if not re.fullmatch(NOME_BACKUP, nome) or not f.is_file():
        raise HTTPException(404, "Backup non trovato")
    return f


def applica_ripristino():
    """I file di un ripristino si mettono al loro posto all'avvio, prima che qualcuno li legga o li riscriva."""
    if not CARTELLA_RIPRISTINO.is_dir():
        return False
    for f in list(CARTELLA_RIPRISTINO.rglob("*")):
        if f.is_file():
            arrivo = CARTELLA / f.relative_to(CARTELLA_RIPRISTINO)
            arrivo.parent.mkdir(exist_ok=True)
            if arrivo.suffix == ".db":          # niente avanzi del database di prima
                for coda in ("-wal", "-shm", "-journal"):
                    arrivo.with_name(arrivo.name + coda).unlink(missing_ok=True)
            os.replace(f, arrivo)
    shutil.rmtree(CARTELLA_RIPRISTINO, ignore_errors=True)
    return True


def prepara_ripristino(contenuto):
    """Mette da parte i file di Raptor Hub: solo quelli con un nome conosciuto."""
    parziale = CARTELLA / "ripristino.parziale"
    shutil.rmtree(parziale, ignore_errors=True)
    noti = file_di_stato()
    for voce, dati in contenuto.items():
        cartella, _, nome = voce.partition("/")
        if cartella == "casahub" and nome in noti:
            scrivi_privato(parziale / nome, dati)
        elif cartella == "eventi" and re.fullmatch(r"[0-9A-Za-z_-]+\.[a-z]+", nome):
            scrivi_privato(parziale / EVENTI.name / nome, dati)
    if not parziale.is_dir():
        raise HTTPException(400, "Nel backup non c'è niente da ripristinare")
    shutil.rmtree(CARTELLA_RIPRISTINO, ignore_errors=True)
    parziale.rename(CARTELLA_RIPRISTINO)


def ripristina_zigbee(contenuto):
    voci = {n: contenuto["zigbee/" + n] for n in Z2M_FILE if "zigbee/" + n in contenuto}
    if not voci:
        return ""
    if not aiutante_aggiornato(7) or not CARTELLA_Z2M.is_dir() or not os.access(CARTELLA_Z2M, os.W_OK):
        raise HTTPException(409, "Per ripristinare anche Zigbee serve Zigbee2MQTT installato e il nuovo abilita-sistema.sh. "
                                 "Oppure togli la spunta a «Ripristina anche la rete Zigbee».")
    sistema("zigbee-ferma")          # da fermo, altrimenti riscrive i suoi file sopra quelli ripristinati
    try:
        for nome, dati in voci.items():
            scrivi_privato_in(CARTELLA_Z2M / nome, dati)
    finally:
        sistema("zigbee-avvia")
    return " Anche la rete Zigbee."


def scrivi_privato_in(percorso, dati):
    """Come scrivi_privato, in una cartella di un altro programma: non ne cambia i permessi."""
    prova = percorso.with_name("." + percorso.name + ".casahub")
    with os.fdopen(os.open(prova, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600), "wb") as f:
        f.write(dati)
    os.replace(prova, percorso)


class NuovoBackup(BaseModel):
    password: str
    dove: str = "locale"      # "locale", "usb", "email" o "scarica"


class Ripristino(BaseModel):
    nome: str
    password: str
    da: str = "locale"
    zigbee: bool = True


class NomeBackup(BaseModel):
    nome: str


@app.get("/api/backup")
def api_backup():
    locali = []
    for f in sorted(CARTELLA_BACKUP.glob("casahub-backup-*.chb"), key=lambda f: f.stat().st_mtime, reverse=True):
        try:
            with open(f, "rb") as aperto:
                testa = testa_backup(aperto.read(2000))[0]
        except (OSError, ValueError):
            continue
        locali.append({"nome": f.name, "kb": max(1, f.stat().st_size // 1024), "data": testa.get("data", ""),
                       "versione": testa.get("versione", "")})
    return {"locali": locali, "usb": aiutante_aggiornato(7), "email": bool(leggi_json(FILE_EMAIL, {}).get("server")),
            "comando": "cd /home/admin && sudo bash abilita-sistema.sh"}


@app.post("/api/backup")
def api_nuovo_backup(b: NuovoBackup, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    if len(b.password) < 6:
        raise HTTPException(400, "La password del backup deve avere almeno 6 caratteri")
    if b.dove not in ("locale", "usb", "email", "scarica"):
        raise HTTPException(400, "scelta non valida")
    with backup_blocco:
        nome = crea_backup(b.password)
        dati = (CARTELLA_BACKUP / nome).read_bytes()
        messaggio = "Backup salvato sulla Raspberry."
        if b.dove == "usb":
            usb("usb-scrivi", nome, dati=dati)
            messaggio = "Backup copiato sulla chiavetta USB (e tenuto anche sulla Raspberry). Puoi toglierla."
        elif b.dove == "email":
            try:
                invia_email(f"Backup di {nome_pannello()}", "In allegato il backup di Raptor Hub. Si ripristina da Manutenzione, "
                            "con la password che hai scelto (qui non c'è scritta).", dati, nome)
            except RuntimeError as e:
                raise HTTPException(502, f"{e} Il backup resta salvato sulla Raspberry.")
            messaggio = "Backup inviato per email (e tenuto anche sulla Raspberry)."
        elif b.dove == "scarica":
            messaggio = "Backup pronto: lo stai scaricando."
    return {"nome": nome, "messaggio": messaggio}


@app.get("/api/backup/usb")
def api_backup_usb():
    with backup_blocco:
        return {"file": sorted(json.loads(usb("usb-elenca")), key=lambda x: x["nome"], reverse=True)}


@app.get("/api/backup/file/{nome}")
def api_scarica_backup(nome: str):
    return FileResponse(file_backup(nome), media_type="application/octet-stream", filename=nome)


@app.post("/api/backup/elimina")
def api_elimina_backup(x: NomeBackup, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    file_backup(x.nome).unlink()
    return {"ok": True}


@app.post("/api/backup/carica")
async def api_carica_backup(richiesta: Request, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    dati = bytearray()
    async for pezzo in richiesta.stream():
        dati += pezzo
        if len(dati) > MASSIMO_BACKUP:
            raise HTTPException(413, "File troppo grande")
    try:
        testa_backup(bytes(dati))
    except ValueError:
        raise HTTPException(400, "Questo file non è un backup di Raptor Hub")
    nome = f"casahub-backup-caricato-{time.strftime('%Y-%m-%d-%H%M%S')}.chb"
    scrivi_privato(CARTELLA_BACKUP / nome, bytes(dati))
    return {"nome": nome}


@app.post("/api/backup/ripristina")
def api_ripristina(r: Ripristino, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    with backup_blocco:
        if r.da == "usb":
            if not re.fullmatch(NOME_BACKUP, r.nome):
                raise HTTPException(404, "Backup non trovato")
            dati = usb("usb-leggi", r.nome)
        else:
            dati = file_backup(r.nome).read_bytes()
        contenuto = apri_backup(dati, r.password)          # password sbagliata: ci si ferma qui
        crea_backup(r.password, "prima-del-ripristino-")
        zigbee = ripristina_zigbee(contenuto) if r.zigbee else ""
        prepara_ripristino(contenuto)
    threading.Timer(1.5, riavvia).start()
    return {"messaggio": "Ripristino fatto." + zigbee + " Riavvio in corso."}


@app.post("/api/valvola")
def api_valvola(v: Valvola, x_casa: str = Header(default="")):
    """Apri o chiudi una valvola a mano, per provarla: testina a 30 o 5 gradi, rele acceso o spento."""
    controlla_origine(x_casa)
    if v.id not in dispositivi or leggi_json(FILE_GENERI, {}).get(v.id) != "valvola":
        raise HTTPException(400, "Questo dispositivo non è segnato come valvola")
    with blocco:
        sue = stanze_valvola(v.id)
        if sue:
            raise HTTPException(409, "Questa valvola la comanda il termostato (" + ", ".join(sue) + ")")
        w = di_connessione.get(v.id)
        stato = stati.get(v.id, {})
        if not w or stato.get("errore"):
            raise HTTPException(404, "La valvola non è raggiungibile")
        voci = dp_testina(dispositivi[v.id])
        if voci:
            comandi = comandi_testina(v.id, v.aperta)
            if not v.aperta:                 # chiusa = 5 gradi, anche se la testina scende di piu
                scala, basso, alto = limiti_testina(voci)[:3]
                comandi[-1] = (comandi[-1][0], int(min(alto, max(basso, 5 * scala))))
            comandi = [(dp, x) for dp, x in comandi if x != "manual" or stato.get("dps", {}).get(dp) != x]
            voluto_testina.pop(v.id, None)
        else:
            if not isinstance(stato.get("dps", {}).get(v.dp), bool):
                raise HTTPException(404, "La valvola non è pronta")
            if any(r["id"] == v.id and r["dp"] == v.dp for r in termostato["caldaia"]):
                raise HTTPException(400, "Questo è il relè della caldaia: comandalo dalla Dashboard")
            comandi = [(v.dp, v.aperta)]
        a_mano[v.id] = (time.time() + PROVA_A_MANO, v.aperta)
        # appena tolta da una stanza il termostato la starebbe ancora richiudendo: da adesso e libera
        if v.id in termostato["testine"]:
            termostato["testine"].remove(v.id)
        termostato["comandati"] = [k for k in termostato["comandati"] if k.rsplit(":", 1)[0] != v.id]
        salva_termostato()
        for chiave in [k for k in comando_dato if k.startswith(v.id + ":")]:
            comando_dato.pop(chiave)         # finita la prova, il termostato riprende subito
    libera_uscita(v.id)
    sblocca_testina(v.id, v.aperta)
    for dp, valore in comandi:
        w.comandi.put((v.id, dp, valore))
    return {"ok": True}


def prova_valvola(ident):
    """Cosa dire sulla scheda mentre la prova a mano e in corso."""
    voce = in_prova(ident)
    return {"aperta": voce[1]} if voce else None


# Eurotronic Spirit: i bit dello stato di errore
ERRORI_EUROTRONIC = ((8, "E1: adattamento alla valvola fallito"), (16, "E2: la valvola si muove troppo piano"),
                     (32, "E3: la valvola è bloccata o non si muove"))


def errore_testina(ident):
    detto = extra_z2m.get(ident, {})
    codice = detto.get("eurotronic_error_status", detto.get("error_status"))
    voci = {c["k"] for c in ((dispositivi.get(ident) or {}).get("z2m") or {}).get("altri", [])}
    if "trv_mode" not in voci or not isinstance(codice, int):
        return ""
    return ", ".join(testo for bit, testo in ERRORI_EUROTRONIC if codice & bit)


def diario_testina(ident):
    """Per capire dove si ferma un comando: cosa e partito, cosa risponde la testina, cosa vuole il termostato."""
    d = dispositivi.get(ident)
    voci = dp_testina(d)
    if not voci:
        return None
    stato, detto = stati.get(ident, {}), extra_z2m.get(ident, {})
    grezzo = stato.get("dps", {}).get(voci["temp_set"][0])
    sue = [z for z in termostato["zone"] if ident in z.get("testine", [])]
    if not sue:
        piano = "Non è associata a nessuna stanza del termostato."
    elif not (termostato["attivo"] or any(gelo.get(z["id"]) for z in sue)):
        piano = "Il termostato è spento: non la comanda."
    else:
        calde = [z["nome"] for z in sue if chiedono.get(z["id"])]
        piano = (f"Il termostato la vuole aperta: {', '.join(calde)} chiede caldo." if calde
                 else f"Il termostato la vuole chiusa: {', '.join(z['nome'] for z in sue)} non chiede caldo.")
    return {"inviato": inviati.get(ident), "piano": piano, "errore": errore_testina(ident),
            "gradi": grezzo / limiti_testina(voci)[0] if isinstance(grezzo, int) else None, "sentita": int(stato.get("agg") or 0),
            "fermo": str(detto.get("heating_stop", "")).upper() == "ON", "modo": str(detto.get("system_mode", ""))}


@app.post("/api/comando")
def api_comando(c: Comando, x_casa: str = Header(default=""), richiesta: Request = None):
    controlla_origine(x_casa)
    if dallo_schermo(richiesta):
        comandabile_dal_monitor(c.id)
        with blocco:
            caldaia = any((r["id"], str(r["dp"])) == (c.id, c.dp) for r in termostato["caldaia"])
        with allarme_blocco:
            sirena = leggi_allarme()["sirena"] == f"{c.id}:{c.dp}"
        if caldaia or sirena:
            raise HTTPException(403, "La caldaia e la sirena si comandano da telefono o computer")
    with blocco:
        w = di_connessione.get(c.id)
        valore = stati.get(c.id, {}).get("dps", {}).get(c.dp)
    if not w or not isinstance(valore, bool):
        raise HTTPException(404, "dispositivo non pronto")
    with allarme_blocco:
        if c.acceso and leggi_allarme()["sirena"] == f"{c.id}:{c.dp}":      # spegnerla si puo sempre
            raise HTTPException(400, "Questa presa è associata all'allarme come sirena")
    libera_uscita(c.id)
    w.comandi.put((c.id, c.dp, c.acceso))
    return {"ok": True}


# ---------------------------------------------------------------- impostazioni e programmi di un dispositivo

NOMI_ACCENSIONE = {"off": "Spenta", "power_off": "Spenta", "0": "Spenta", "on": "Accesa", "power_on": "Accesa", "previous": "Come prima", "toggle": "Al contrario di prima",
                   "1": "Accesa", "memory": "Come prima", "last": "Come prima", "2": "Come prima"}
NOMI_SPIA = {"none": "Sempre spenta", "relay": "Accesa quando la presa è accesa",
             "pos": "Accesa quando la presa è spenta", "on": "Sempre accesa", "off": "Sempre spenta"}
# codice Tuya -> (etichetta, spiegazione, nomi delle scelte)
IMPOSTAZIONI = {
    "relay_status": ("Quando torna la corrente", "Come si ritrova la presa dopo un blackout", NOMI_ACCENSIONE),
    "light_mode": ("Spia luminosa", "La lucina sul dispositivo", NOMI_SPIA),
    "indicator_mode": ("Spia luminosa", "La lucina sul dispositivo", NOMI_SPIA),
    "child_lock": ("Blocco bambini", "Disattiva il tasto sul dispositivo", {}),
    "switch_backlight": ("Retroilluminazione", "", {}),
    "backlight_switch": ("Retroilluminazione", "", {}),
}


def voci_impostazioni(d):
    """Le impostazioni che questo dispositivo dichiara di avere."""
    mappa = d.get("mapping") or {}
    voci = []
    conti = sum(str(i.get("code", "")).startswith("countdown") for i in mappa.values())
    for dp, info in sorted(mappa.items(), key=lambda x: int(x[0])):
        codice, genere = str(info.get("code", "")), info.get("type")
        extra = valori_mappa(info)
        conto = re.fullmatch(r"countdown(?:_(\w+))?", codice)
        if conto and genere == "Integer":
            coda = (conto.group(1) or "") if conti > 1 else ""
            voci.append({"dp": dp, "codice": codice, "tipo": "minuti",
                         "nome": "Conto alla rovescia" + (" " + coda.replace("usb", "USB ") if coda else ""),
                         "aiuto": "Passati questi minuti la presa cambia stato (0 = spento)",
                         "massimo": int(extra.get("max", 86400)) // 60})
        elif codice in IMPOSTAZIONI:
            nome, aiuto, nomi = IMPOSTAZIONI[codice]
            voce = {"dp": dp, "codice": codice, "nome": nome, "aiuto": aiuto}
            if genere == "Boolean":
                voci.append({**voce, "tipo": "siono"})
            elif genere == "Enum" and extra.get("range"):
                voci.append({**voce, "tipo": "scelta",
                             "opzioni": [[v, nomi.get(v, v)] for v in map(str, extra["range"])]})
    for extra_voce in (voce_riposo(d), *voci_conferma(d), voce_cadenza(d)):
        if extra_voce:
            voci.append(extra_voce)
    return voci_comandi(d) + voci


def prese_di(d, rete=None):
    """Le prese di un dispositivo, per i programmi orari."""
    rete = leggi_json(FILE_IP, {}) if rete is None else rete
    return [(dp, c) for dp, c in comandi_scenario(d, rete) if c not in IMPOSTAZIONI]


def trova_dispositivo(ident):
    d = dispositivi.get(ident)
    if not d:
        raise HTTPException(404, "dispositivo non trovato")
    return d


@app.get("/api/dispositivi/{ident}/impostazioni")
def api_impostazioni(ident: str):
    d = trova_dispositivo(ident)
    voci = voci_impostazioni(d)
    with blocco:
        attuali = dict(stati.get(ident, {}).get("dps", {}))
    avviso = ""
    if "z2m" not in d and any(v["dp"] not in attuali for v in voci):       # quello che il dispositivo non dice, lo sa l'account
        try:
            risposta = apri_cloud().getstatus(ident)
            controlla_risposta(risposta)
            per_codice = {x["code"]: x["value"] for x in risposta["result"]}
            for v in voci:
                if v["dp"] not in attuali and v["codice"] in per_codice:
                    attuali[v["dp"]] = per_codice[v["codice"]]
        except Exception as e:
            avviso = f"Account Tuya non raggiungibile: {e}"
    if "z2m" in d:
        scelto = leggi_json(FILE_RIPOSO, {}).get(ident, 60)
        regolabile = "motion_timeout" in {i.get("code") for i in (dispositivi.get(ident, {}).get("mapping") or {}).values()}
        attuali["riposo"] = str(scelto if regolabile else max(60, scelto))
        attuali["conferma_n"], attuali["conferma_t"] = map(str, scelta_conferma(ident))
        attuali["cadenza"] = str(leggi_json(FILE_CADENZA, {}).get(ident, {}).get("minuti", 60))
    chiedere = {c["k"]: "" for c in d.get("z2m", {}).get("altri", []) if c["legge"] and c["k"] not in extra_z2m.get(ident, {})}
    if chiedere:        # arriveranno tra un attimo: il pannello rilegge
        try:
            ponte.mqtt.pubblica(f"{Z2M}{d['z2m']['nome']}/get", chiedere)
            time.sleep(1)
        except OSError:
            pass
    for v in voci:
        if v["dp"].startswith("x:"):
            attuali[v["dp"]] = valore_comando(d, v["dp"][2:])
        v["valore"] = attuali.get(v["dp"])
        if v["tipo"] == "minuti" and isinstance(v["valore"], int):
            v["valore"] = (v["valore"] + 59) // 60
    return {"voci": voci, "avviso": avviso}


class Impostazione(BaseModel):
    dp: str
    valore: bool | int | float | str


@app.post("/api/dispositivi/{ident}/impostazioni")
def api_imposta(ident: str, s: Impostazione, x_casa: str = Header(default=""), richiesta: Request = None):
    controlla_origine(x_casa)
    if dallo_schermo(richiesta):          # dal monitor solo luminosita e colore delle luci, non le altre impostazioni
        comandabile_dal_monitor(ident)
        if s.dp not in [v["dp"] for v in comandi_luce(trova_dispositivo(ident))]:
            raise HTTPException(403, "Si cambia da telefono o computer")
    voce = next((v for v in voci_impostazioni(trova_dispositivo(ident)) if v["dp"] == s.dp), None)
    valore = s.valore
    if not voce:
        raise HTTPException(400, "impostazione sconosciuta")
    if s.dp.startswith("x:"):
        manda_comando_extra(trova_dispositivo(ident), s.dp[2:], valore)
        return {"ok": True}
    if voce["tipo"] == "siono" and isinstance(valore, bool):
        pass
    elif voce["tipo"] == "scelta" and valore in [o[0] for o in voce["opzioni"]]:
        pass
    elif voce["tipo"] == "minuti" and type(valore) is int and 0 <= valore <= voce["massimo"]:
        valore *= 60
    else:
        raise HTTPException(400, "valore non valido")
    if s.dp == "cadenza":
        with blocco:
            if ident not in di_connessione:
                raise HTTPException(409, "Zigbee2MQTT non risponde")
        imposta_cadenza(trova_dispositivo(ident), int(valore))
        return {"ok": True}
    if s.dp in ("conferma_n", "conferma_t"):
        scelte = leggi_json(FILE_CONFERMA, {})
        scelte.setdefault(ident, {})[s.dp[-1]] = int(valore)
        FILE_CONFERMA.write_text(json.dumps(scelte), encoding="utf-8")
        rilevamenti.pop(ident, None)
        return {"ok": True, "messaggio": avviso_conferma(trova_dispositivo(ident))}
    if s.dp == "riposo":
        imposta_riposo(trova_dispositivo(ident), int(valore))
        return {"ok": True}
    with blocco:
        w = di_connessione.get(ident)
    if not w:
        raise HTTPException(409, "dispositivo non raggiungibile")
    libera_uscita(ident)
    w.comandi.put((ident, s.dp, valore))
    return {"ok": True}


def fuso_raspberry():
    return leggi_comando("timedatectl", "show", "-p", "Timezone", "--value") or "Europe/Rome"


def chiedi_timer(url, azione="GET", corpo=None):
    try:
        return chiedi_tuya(url, azione, corpo)
    except Exception as e:
        raise HTTPException(502, f"Tuya ha risposto: {e}")


def un_programma(t, modificabile):
    """Riassume un programma letto dal cloud, qualunque forma abbia."""
    funzioni = t.get("functions") or [f for i in t.get("instruct") or [] for f in i.get("functions") or []]
    cicli = str(t.get("loops") or "0000000")
    attivo = t.get("enable") if "enable" in t else str(t.get("status", "1")) == "1"
    return {"id": str(t.get("timer_id") or t.get("time_id") or "") if modificabile else "",
            "ora": str(t.get("time", "")), "data": str(t.get("date") or ""), "nome": t.get("alias_name") or "",
            # Tuya conta i giorni dalla domenica, il pannello dal lunedi
            "giorni": sorted((i + 6) % 7 for i, c in enumerate(cicli[:7]) if c == "1"),
            "azioni": [{"codice": str(f.get("code", "")), "valore": f.get("value")} for f in funzioni],
            "attivo": bool(attivo)}


def vecchi_programmi(nodo, resto=None):
    """La vecchia forma e annidata (categorie, gruppi, timer): cerca le voci che hanno un orario."""
    resto = resto or {}
    if isinstance(nodo, list):
        return [t for x in nodo for t in vecchi_programmi(x, resto)]
    if not isinstance(nodo, dict):
        return []
    qui = {**resto, **{k: v for k, v in nodo.items() if k not in ("groups", "timers")}}
    if "time" in nodo and (nodo.get("functions") or nodo.get("instruct")):
        return [qui]
    return [t for k in ("groups", "timers") for t in vecchi_programmi(nodo.get(k), qui)]


@app.get("/api/dispositivi/{ident}/timer")
def api_timer(ident: str):
    trova_dispositivo(ident)
    elenco = chiedi_timer(f"/v2.0/cloud/timer/device/{ident}") or []
    if isinstance(elenco, dict):
        elenco = elenco.get("list") or elenco.get("timers") or []
    programmi = [un_programma(t, True) for t in elenco if isinstance(t, dict)]
    if not programmi:       # quelli salvati nella forma vecchia: si possono solo leggere
        try:
            programmi = [un_programma(t, False)
                         for t in vecchi_programmi(chiedi_tuya(f"/v1.0/devices/{ident}/timers"))]
        except Exception as e:
            print("Programmi (forma vecchia) non letti:", e)
    return {"programmi": sorted(programmi, key=lambda t: t["ora"])}


class Programma(BaseModel):
    ora: str
    giorni: list[int] = []
    codice: str
    accendi: bool


@app.post("/api/dispositivi/{ident}/timer")
def api_nuovo_timer(ident: str, n: Programma, x_casa: str = Header(default="")):
    controlla_origine(x_casa)
    codici = [codice for _, codice in prese_di(trova_dispositivo(ident))]
    if n.codice not in codici or not re.fullmatch(r"([01]\d|2[0-3]):[0-5]\d", n.ora) \
            or any(g not in range(7) for g in n.giorni):
        raise HTTPException(400, "programma non valido")
    corpo = {"alias_name": "Raptor Hub", "category": "timer", "timezone_id": fuso_raspberry(), "time": n.ora,
             "loops": "".join("1" if (i + 6) % 7 in n.giorni else "0" for i in range(7)),
             "functions": [{"code": n.codice, "value": n.accendi}]}
    if not n.giorni:        # una volta sola: oggi, oppure domani se l'ora e passata
        quando = time.time() + (86400 if n.ora <= time.strftime("%H:%M") else 0)
        corpo["date"] = time.strftime("%Y%m%d", time.localtime(quando))
    chiedi_timer(f"/v2.0/cloud/timer/device/{ident}", "POST", corpo)
    return {"ok": True}


class StatoProgramma(BaseModel):
    attivo: bool


def controlla_timer(ident, numero, x_casa):
    controlla_origine(x_casa)
    trova_dispositivo(ident)
    if not re.fullmatch(r"[A-Za-z0-9_-]{1,64}", numero):
        raise HTTPException(400, "programma non valido")


@app.post("/api/dispositivi/{ident}/timer/{numero}/stato")
def api_stato_timer(ident: str, numero: str, s: StatoProgramma, x_casa: str = Header(default="")):
    controlla_timer(ident, numero, x_casa)
    chiedi_timer(f"/v2.0/cloud/timer/device/{ident}/state", "PUT", {"timer_id": numero, "enable": s.attivo})
    return {"ok": True}


@app.post("/api/dispositivi/{ident}/timer/{numero}/elimina")
def api_elimina_timer(ident: str, numero: str, x_casa: str = Header(default="")):
    controlla_timer(ident, numero, x_casa)
    try:
        r = apri_cloud().cloudrequest(f"/v2.0/cloud/timer/device/{ident}/batch", action="DELETE",
                                      post={"timer_ids": numero}, query={"timer_ids": numero})
        controlla_risposta(r)
    except Exception as e:
        raise HTTPException(502, f"Tuya ha risposto: {e}")
    return {"ok": True}


ACCESSO = """<!doctype html>
<html lang="it"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>__NOME__ - Accesso</title>
<style>
 :root{color-scheme:dark;--tess:#151b25;--tess-ko:#14161b;--pallino:#2a3240;--spento:#3a4350;--fondo:#090c10;--testo:#e9edf2;--linea:#262d37;--muto2:#9aa4b2;--muto:#8d98a7;--accento:#f8c51c;--scelto:#1d1906;--bordo-btn:#333b47;--btn:#151a21;--bordo-card:#2b333e;--card:#11151c;--testo2:#cfd6df;--campo:#0b0f15;--card2:#151b25;--rosso-bordo:#c02c48;--off1:#2a1119;--off2:#0f0a0e;--rosso:#ff4d6a;--off-chip:#2a0d14;--off-chip-bordo:#8f1f34;--verde:#00e676;--versione:#667080;}
 :root[data-tema="chiaro"]{color-scheme:light;--tess:#fff;--tess-ko:#e2dfd7;--pallino:#efede6;--spento:#cfcabb;--fondo:#eceae4;--testo:#17150e;--linea:#d8d4c6;--muto2:#524d3c;--muto:#6b6655;--accento:#b87b00;--scelto:#f8efcf;--bordo-btn:#cfcabb;--btn:#f7f6f2;--bordo-card:#d8d4c6;--card:#f6f5f1;--testo2:#2f2c22;--campo:#fbfaf7;--card2:#fbfaf7;--rosso-bordo:#d9304f;--off1:#fde6ea;--off2:#fbdde2;--rosso:#c4173a;--off-chip:#fbdde2;--off-chip-bordo:#e2556e;--verde:#067a40;--versione:#6b6655;}
 [hidden]{display:none!important}
 *{box-sizing:border-box}
 body{margin:0;min-height:100vh;display:grid;place-items:center;padding:16px;background:var(--fondo);color:var(--testo);font:14px Inter,"Segoe UI",system-ui,sans-serif}
 form{width:min(380px,100%);background:var(--card);border:1px solid var(--accento);border-radius:12px;padding:28px}
 h1{margin:0 0 4px;font-size:25px;font-weight:900;letter-spacing:4px} h1 span{color:var(--accento)}
 h1{text-transform:uppercase;overflow-wrap:anywhere}
 p{color:var(--testo2);line-height:1.5}
 label{display:block;margin-top:14px;font-size:11px;font-weight:800;color:var(--muto2);text-transform:uppercase}
 input{display:block;width:100%;margin-top:6px;background:var(--campo);color:var(--testo);border:1px solid var(--bordo-btn);border-radius:7px;padding:11px;font:inherit}
 button{width:100%;margin-top:20px;border:0;border-radius:7px;padding:12px;background:linear-gradient(#ffd63a,#f0b90d);color:#14110a;font-family:inherit;font-weight:800;text-transform:uppercase;cursor:pointer}
 #errore{color:var(--rosso);min-height:1.5em;margin:12px 0 0}
 small{display:block;color:var(--muto);line-height:1.5}
</style></head><body>
<form><h1>__LOGO__</h1><p id="spiega"></p>
 <label>Password<input type="password" id="pw" required autofocus></label>
 <label id="ripeti">Ripeti la password<input type="password" id="pw2"></label>
 <p id="errore" role="alert"></p><button></button><small id="aiuto"></small>
 <small>versione __VERSIONE__</small></form>
<script>
const nuova = __NUOVA__, $ = s => document.querySelector(s);
$("#spiega").textContent = nuova ? "Primo accesso: scegli la password del pannello (almeno 6 caratteri)." : "Inserisci la password del pannello.";
$("button").textContent = nuova ? "Crea password" : "Entra";
$("#ripeti").hidden = !nuova;
$("#aiuto").textContent = nuova ? "" : "Password dimenticata? Cancella il file accesso.json sul sistema e ricarica la pagina.";
$("form").onsubmit = async e => {
  e.preventDefault();
  if(nuova && $("#pw").value !== $("#pw2").value){$("#errore").textContent="Le due password sono diverse"; return}
  try{
    const r = await fetch("/accesso",{method:"POST",headers:{"Content-Type":"application/json","X-Casa":"1"},body:JSON.stringify({password:$("#pw").value})});
    if(r.ok){location.href = navigator.userAgent.includes("RaptorApp/") ? "/schermo" : "/"; return}
    const j = await r.json().catch(()=>({})); $("#errore").textContent = j.detail || "Errore";
  }catch(x){$("#errore").textContent="Sistema non raggiungibile"}
};
</script></body></html>"""


PAGINA = """<!doctype html>
<html lang="it"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>__NOME__</title>
<style>
 :root{color-scheme:dark;--tess:#151b25;--tess-ko:#14161b;--pallino:#2a3240;--spento:#3a4350;--fondo:#090c10;--testo:#e9edf2;--linea:#262d37;--muto2:#9aa4b2;--muto:#8d98a7;--accento:#f8c51c;--scelto:#1d1906;--bordo-btn:#333b47;--btn:#151a21;--bordo-card:#2b333e;--card:#11151c;--testo2:#cfd6df;--campo:#0b0f15;--card2:#151b25;--rosso-bordo:#c02c48;--off1:#2a1119;--off2:#0f0a0e;--rosso:#ff4d6a;--off-chip:#2a0d14;--off-chip-bordo:#8f1f34;--verde:#00e676;--versione:#667080;}
 :root[data-tema="chiaro"]{color-scheme:light;--tess:#fff;--tess-ko:#e2dfd7;--pallino:#efede6;--spento:#cfcabb;--fondo:#eceae4;--testo:#17150e;--linea:#d8d4c6;--muto2:#524d3c;--muto:#6b6655;--accento:#b87b00;--scelto:#f8efcf;--bordo-btn:#cfcabb;--btn:#f7f6f2;--bordo-card:#d8d4c6;--card:#f6f5f1;--testo2:#2f2c22;--campo:#fbfaf7;--card2:#fbfaf7;--rosso-bordo:#d9304f;--off1:#fde6ea;--off2:#fbdde2;--rosso:#c4173a;--off-chip:#fbdde2;--off-chip-bordo:#e2556e;--verde:#067a40;--versione:#6b6655;}
 :root{--piu:2px}
 :root[data-testo="normale"]{--piu:0px}
 :root[data-testo="grande"]{--piu:4px}
 *{box-sizing:border-box}
 body{margin:0;background:var(--fondo);color:var(--testo);font:calc(14px + var(--piu,0px)) Inter,"Segoe UI",system-ui,sans-serif}
 [hidden]{display:none!important}
 #app{display:grid;grid-template-columns:calc(220px + var(--piu,0px)*10) minmax(0,1fr);min-height:100vh}
 nav{border-right:1px solid var(--linea);padding-top:20px}
 .logo{text-transform:uppercase;overflow-wrap:anywhere;font-size:calc(25px + var(--piu,0px));font-weight:900;letter-spacing:4px;padding:0 20px 24px}
 b.giallo,.giallo{color:var(--accento)}
 nav button{display:block;width:100%;text-align:left;background:none;border:0;border-left:3px solid transparent;color:var(--muto2);padding:13px 18px;font-family:inherit;font-size:calc(12px + var(--piu,0px));font-weight:800;text-transform:uppercase;letter-spacing:1px;cursor:pointer}
 #sotto button{padding-left:36px} #gruppo span{float:right}
 #adesso{flex:1;text-align:center;line-height:1.15} #adesso[hidden]{display:none} #adesso b{display:block;font-size:30px;font-weight:800;font-variant-numeric:tabular-nums} #adesso span{color:var(--muto);font-size:14px;text-transform:capitalize}
 main.dataora #adesso{display:none}
 main.fuori-casa header .azioni,main.fuori-casa #msg:not(.errore){display:none}
 main.sistema header .azioni,main.sistema #conta,main.sistema #msg{display:none}
 .oragrande{font-size:clamp(40px,11vw,68px);font-weight:800;line-height:1.05;font-variant-numeric:tabular-nums}
 .orologio{text-align:center} .orologio .azioni{justify-content:center;margin:12px 0 18px} .giorno{font-size:18px;color:var(--muto2);text-transform:capitalize}
 .tessere{display:grid;grid-template-columns:repeat(auto-fit,minmax(190px,1fr));gap:10px;text-align:left}
 .tessera{background:var(--card2);border:1px solid var(--bordo-card);border-radius:12px;padding:12px 14px;min-width:0}
 .tessera small{display:block;color:var(--muto);font-size:12px;font-weight:800;text-transform:uppercase} .tessera b{display:block;margin-top:4px;font-size:16px;overflow-wrap:anywhere}
 #rete .capo{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:10px}
 .percorso{display:flex;align-items:center;justify-content:center;gap:8px;margin:20px 0}
 .nodo{display:flex;flex-direction:column;align-items:center;gap:2px;min-width:0;text-align:center} .nodo span{color:var(--muto);font-size:14px}
 .ic-rete{width:56px;height:56px;fill:none;stroke:var(--accento);stroke-width:2.5;stroke-linecap:round;stroke-linejoin:round}
 .filo{flex:1;max-width:260px;display:flex;flex-direction:column;align-items:center;position:relative;color:var(--muto);font-size:13px}
 .filo::before{content:"";position:absolute;left:0;right:0;top:18px;border-top:3px dashed var(--verde)} .filo .ic-rete{width:36px;height:36px;background:var(--card);position:relative;padding:0 6px}
 .scelta-ip{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:10px;margin-bottom:14px}
 .opzione{font:inherit;text-align:left;background:var(--btn);color:var(--testo);border:2px solid var(--bordo-btn);border-radius:12px;padding:14px;cursor:pointer}
 .opzione b{display:block;font-size:17px} .opzione span{color:var(--muto);font-size:14px} .opzione.on{border-color:var(--accento);background:var(--scelto)} #rete pre{background:var(--campo);border-radius:7px;padding:10px;overflow:auto}
 nav button.att{color:var(--accento);background:var(--scelto);border-left-color:var(--accento)}
 main{padding:20px 24px 50px;min-width:0}
 header{display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap;border-bottom:1px solid var(--linea);padding-bottom:14px}
 h1{margin:0;font-size:calc(21px + var(--piu,0px));text-transform:uppercase}
 .muto{color:var(--muto);font-size:calc(12px + var(--piu,0px))}
 .azioni{display:flex;gap:8px;flex-wrap:wrap}
 .btn{border:1px solid var(--bordo-btn);background:var(--btn);color:var(--testo);border-radius:7px;padding:10px 16px;font-family:inherit;font-weight:800;font-size:calc(12px + var(--piu,0px));text-transform:uppercase;cursor:pointer}
 .btn.giallo{background:linear-gradient(#ffd63a,#f0b90d);color:#14110a;border:0}
 .btn:disabled{opacity:.45;cursor:default}
 .via-avviso{background:none;border:0;color:inherit;font:inherit;cursor:pointer;padding:2px 10px;margin-left:6px} .via-avviso[hidden]{display:none}
 #avvisi div:not(:empty){margin-top:12px;color:var(--accento);font-size:calc(13px + var(--piu,0px))}
 h2{margin:24px 0 12px;font-size:calc(14px + var(--piu,0px));letter-spacing:5px;text-transform:uppercase}
 .griglia{display:grid;gap:14px;grid-template-columns:repeat(auto-fill,minmax(230px,1fr))}
 .griglia{display:grid;gap:14px;align-items:stretch;grid-template-columns:repeat(auto-fill,minmax(min(100%,230px),1fr))}
 .griglia.g-tessere{grid-template-columns:repeat(auto-fill,minmax(min(46%,calc(200px + var(--piu,0px)*8)),1fr))}
 .griglia.g-righe{gap:10px;grid-template-columns:repeat(auto-fill,minmax(min(100%,390px),1fr))}
 .griglia.g-pannelli{align-items:start}
 .c{position:relative;background:var(--tess);border:1px solid var(--bordo-card);min-width:0}
 .nome{font-weight:800;font-size:calc(14px + var(--piu,0px));overflow-wrap:break-word;hyphens:auto}
 .stato{color:var(--muto);font-size:calc(12px + var(--piu,0px));margin-top:2px}
 .ko .avviso-ko{color:var(--rosso);font-weight:800}
 .maniglia{width:30px;height:28px;flex:none;border:0;background:none;color:var(--muto2);font-size:calc(18px + var(--piu,0px));line-height:1;cursor:grab;border-radius:6px}
 .maniglia:hover{background:var(--pallino);color:var(--accento)}
 .comandi-scheda{display:flex;gap:2px;flex:none} .t-tessere.acceso .imposta{color:#4a3d08}
 .imposta{cursor:pointer}
 #disp{width:min(520px,94vw);max-height:92vh;overflow:auto}
 #disp h4{margin:18px 0 8px;font-size:calc(12px + var(--piu,0px));text-transform:uppercase;color:var(--accento)}
 #disp .voce{margin-top:12px;grid-template-columns:1fr;gap:4px} #disp .azioni{margin-top:12px} #disp .voce small{display:block;color:var(--muto);margin-top:3px}
 #disp .prog{display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap;border-top:1px solid var(--linea);padding:9px 0}
 #disp .prog.fermo>div:first-child{opacity:.5} #disp .prog .azioni{margin:0}
 #disp .giorni{display:flex;flex-wrap:wrap;gap:5px;margin-top:10px} #disp .giorni button{padding:8px 9px;min-width:0}
 .c.sopra{outline:3px dashed var(--accento);outline-offset:3px}
 .leva-d{width:46px;height:26px;flex:none;border:0;padding:0;border-radius:13px;background:var(--spento);position:relative;cursor:pointer}
 .leva-d::after{content:"";position:absolute;width:20px;height:20px;border-radius:10px;background:#fff;top:3px;left:3px;transition:left .15s}
 .leva-d.on{background:#f0b90d} .leva-d.on::after{left:23px}
 .prese{display:flex;flex-wrap:wrap;gap:5px}
 .presa{min-width:34px;border:0;border-radius:9px;background:var(--pallino);color:var(--testo);padding:8px 6px;font-family:inherit;font-weight:800;font-size:calc(11px + var(--piu,0px));cursor:pointer}
 .presa.on{background:#08773f;color:#fff}
.prese.con-nomi{display:grid;grid-template-columns:repeat(auto-fit,minmax(78px,1fr));width:100%} .prese.con-nomi .presa{padding:9px 6px;overflow-wrap:anywhere;line-height:1.25;min-width:0}
 .riga.multi{min-height:56px;align-items:center} .riga.multi .leva-d{width:72px;height:40px;border-radius:20px;touch-action:manipulation} .riga.multi .leva-d::after{width:32px;height:32px;border-radius:16px;top:4px;left:4px} .riga.multi .leva-d.on::after{left:36px}
 .leva-d:disabled,.presa:disabled,.tondo:disabled{opacity:.45;cursor:default}
 .finestra.mosso{color:var(--accento)}
 .indirizzo{display:block;width:100%;font-weight:400;color:var(--muto2);font-size:calc(11px + var(--piu,0px));word-break:break-all;user-select:all}
 .rigavpn{display:flex;justify-content:space-between;gap:12px;flex-wrap:wrap;padding:8px 0;border-bottom:1px solid var(--pallino)} .rigavpn b{user-select:all;word-break:break-all}
 .link-vpn{font:700 17px monospace;padding:14px;border:2px dashed #f0b90d;border-radius:10px;user-select:all;word-break:break-all;margin-bottom:10px}
 .attesa-vpn{display:flex;gap:12px;align-items:center} a.btn{display:inline-block;text-decoration:none}
 dialog.riavvio{width:100vw;height:100dvh;max-width:none;max-height:none;margin:0;border:0;border-radius:0;background:var(--sfondo,var(--card));text-align:center}
 dialog.riavvio[open]{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:16px}
 .piede{margin-top:auto;display:grid;justify-items:center;gap:6px;text-align:center;border-top:1px solid #8884;padding-top:9px}
 .eta{color:var(--muto2);font-size:calc(11px + var(--piu,0px))}
 .ultimo-mov{display:grid;justify-items:center;gap:1px} .ultimo-mov small{color:var(--muto2);font-size:calc(11px + var(--piu,0px))} .ultimo-mov b{font-size:calc(12px + var(--piu,0px))}
 .t-righe .piede{order:5;flex:1 0 100%} .t-pannelli{display:flex;flex-direction:column} .t-pannelli .corpo{flex:1} .t-pannelli .piede{padding:9px 14px 10px}
 .t-tessere.acceso .piede .eta,.t-tessere.acceso .piede .nota{color:#3a3005}
 .tondo{width:52px;height:52px;flex:none;border-radius:26px;border:0;padding:0;background:var(--pallino);color:var(--muto2);display:grid;place-items:center;cursor:pointer}
 span.tondo{cursor:default} .tondo.aperta{color:var(--accento)}
 .finestra{display:flex;align-items:center;gap:8px;font-weight:800;font-size:calc(12px + var(--piu,0px))}
 .icone{display:grid;grid-template-columns:repeat(auto-fill,minmax(130px,1fr));gap:10px}
 .icona{display:grid;grid-template-columns:1fr 1fr;gap:6px;justify-items:center;background:var(--pallino);color:var(--testo);border:3px solid transparent;border-radius:14px;padding:10px 6px;cursor:pointer;font-family:inherit}
 .icona.att{border-color:#f0b90d} .icona span{display:grid;justify-items:center;gap:2px}
 .icona small{font-size:calc(11px + var(--piu,0px));color:var(--muto2)} .icona b{grid-column:1/-1;font-size:calc(12px + var(--piu,0px))}
 .t-tessere{border-radius:22px;padding:16px;min-height:176px;display:flex;flex-direction:column;justify-content:space-between;gap:14px}
 .t-tessere .testa{display:flex;justify-content:space-between;align-items:flex-start}
 .t-tessere.acceso{background:linear-gradient(150deg,#ffe27a,#f6c21c);border-color:#f0b90d;color:#17150e}
 .t-tessere.acceso .stato,.t-tessere.acceso .maniglia{color:#4a3d08}
 .t-tessere.acceso .tondo{background:#17150e;color:#ffd63a}
 .t-tessere.ko{background:var(--tess-ko)} .t-tessere.ko .nome{color:var(--muto)}
 .t-tessere .prese{margin-top:8px}
 .t-righe{display:flex;flex-wrap:wrap;align-items:center;gap:12px;border-radius:12px;border-left:5px solid var(--spento);padding:12px 12px 12px 16px;min-height:70px}
 .t-righe.acceso{border-left-color:#f0b90d} .t-righe.ko{border-left-color:var(--rosso-bordo);background:var(--tess-ko)}
 .t-righe .x{flex:1 1 0;min-width:0}
 .t-righe .prese{order:3;flex:1 0 100%}
 .t-pannelli{border-radius:14px;overflow:hidden}
 .t-pannelli .testa{display:flex;align-items:center;gap:9px;padding:9px 8px 9px 14px;border-bottom:1px solid var(--linea)}
 .t-pannelli .testa .nome{flex:1}
 .pallino{width:10px;height:10px;border-radius:5px;background:var(--verde);flex:none} .ko .pallino{background:var(--rosso)}
 .t-pannelli .corpo{padding:12px 14px 14px}
 .valori{display:flex;flex-wrap:wrap;gap:8px;margin-bottom:10px}
 .valori div{flex:1 1 80px;background:var(--pallino);border-radius:9px;padding:8px 6px;text-align:center}
 .valori b{display:block;font-size:calc(15px + var(--piu,0px))} .valori span{font-size:calc(10px + var(--piu,0px));color:var(--muto);text-transform:uppercase}
 .riga{display:flex;justify-content:space-between;align-items:center;gap:10px;padding:5px 0;font-weight:600}
 .t-scena{border-radius:14px;padding:16px;display:flex;flex-direction:column;justify-content:space-between;gap:14px}
 .ip{margin-top:10px}
 #energia [hidden],#email [hidden]{display:none!important}
#pinze{display:grid;gap:12px;grid-template-columns:repeat(auto-fit,minmax(min(100%,320px),1fr));container-type:inline-size}
#pinze.gruppi{grid-template-columns:repeat(auto-fit,minmax(min(100%,652px),1fr))}
.en-gruppo{display:grid;gap:12px;grid-template-columns:repeat(auto-fill,minmax(min(100%,320px),1fr));min-width:0;align-content:start}
.en-pinza{width:100%;max-width:640px;justify-self:center;min-width:0;container-type:inline-size;border:1px solid var(--bordo-card);background:var(--card);border-radius:12px;padding:16px 20px}
@container (max-width:290px){.en-tab{font-size:14px;column-gap:8px!important} .en-tab .en-euro{min-width:0!important}}
.en-testa{display:flex;align-items:center;gap:8px;font-size:17px} .en-testa b{flex:1;overflow-wrap:anywhere}
.en-testa i,#en-totali i{display:inline-block;width:12px;height:12px;border-radius:50%;flex:none;margin-right:6px}
.en-matita{padding:4px 10px} .en-watt{font-size:34px;font-weight:700;margin:4px 0} .en-watt.muto{font-size:20px}
 .en-tipo{font-size:13px;color:var(--muto);margin-top:2px} .en-tipo.fv{color:#c98a00;font-weight:700}
 .en-tab{display:grid;grid-template-columns:1fr auto auto;gap:4px 14px;margin-top:8px;font-variant-numeric:tabular-nums} .en-tab.senza{grid-template-columns:1fr auto}
 .en-tab b{text-align:right;white-space:nowrap} .en-tab .en-euro{min-width:64px}
.en-giro{display:flex;align-items:center;justify-content:space-between;gap:10px;margin:14px 0;text-align:center}
.en-giro button:disabled{opacity:.35}
.en-scritta{font-size:11px;fill:currentColor} .en-zona{cursor:pointer}
 .en-scritta.cons{fill:var(--rosso);font-weight:700} .en-scritta.prod{fill:var(--verde);font-weight:700}
 .en-col.cons{fill:var(--rosso)} .en-col.prod{fill:var(--verde)} .en-base{stroke:currentColor;stroke-width:1.5} .en-griglia{stroke:currentColor;stroke-opacity:.18}
 #en-grafico svg{display:block;margin-top:6px} .en-stili .btn{padding-left:4px!important;padding-right:4px!important;min-width:0}
@media (max-width:360px){.en-riepilogo{font-size:12px!important} .en-quadro{column-gap:6px!important}}
 .en-conti{container-type:inline-size;margin-bottom:12px} .en-due{display:flex;gap:6px} .en-due>.en-num{flex:1 1 0;min-width:0}
 .en-num{border:2px solid;border-radius:12px;padding:6px clamp(5px,1.6cqw,12px);background:color-mix(in srgb,currentColor 9%,transparent)}
 .en-num.cons{color:var(--rosso)} .en-num.prod{color:var(--verde)}
 .en-num b{display:block;font-size:clamp(11px,3.7cqw,13px);white-space:nowrap} .en-num strong{display:block;font-size:clamp(15px,5.2cqw,26px);line-height:1.3} .en-num strong small{font-size:.65em} .en-num span{display:block;font-weight:700;color:var(--testo);font-size:clamp(11px,3.6cqw,14px)}
 .en-stili .btn{flex:1}
 .en-righe{margin-top:8px} .en-legenda{text-align:right;font-size:12px}
 .en-riga{display:grid;grid-template-columns:52px minmax(0,1fr) 56px;gap:8px;align-items:center;padding:6px 0;border-bottom:1px solid var(--linea)}
 .en-riga.solo{grid-template-columns:52px minmax(0,1fr)} .en-riga>span{font-weight:700;font-size:13px}
 .en-barra{display:flex;align-items:center;gap:6px;margin:2px 0;font-size:12px} .en-barra i{display:block;height:15px;border-radius:4px;background:currentColor;min-width:2px}
 .en-barra.cons{color:var(--rosso)} .en-barra.prod{color:var(--verde)} .en-scarto{text-align:right;font-size:14px}
 .en-dettaglio .rosso,.en-quadro .rosso,.en-scarto.rosso{color:var(--rosso)} .en-dettaglio .verde,.en-quadro .verde,.en-scarto.verde{color:var(--verde)}
 .en-riepilogo{width:100%;max-width:640px;justify-self:center;min-width:0;margin:0;padding:16px 20px!important;font-size:15px} .en-riepilogo h3{margin:0 0 12px!important;font-size:16px!important}
 #pinze .en-riepilogo{margin:0}
 .en-gruppo>.en-riepilogo{grid-column:1/-1;max-width:none}
 /* se non ci sta di fianco alle due schede va sotto, largo quanto loro */
 @container (max-width:983px){#pinze:not(.gruppi)>.en-riepilogo{grid-column:1/-1;max-width:none}}
 .en-quadro{display:grid;grid-template-columns:auto repeat(3,minmax(0,1fr));gap:7px 10px;font-variant-numeric:tabular-nums} .en-quadro b{text-align:right}
 .en-pinza.cons{border-left:6px solid var(--rosso)} .en-pinza.fv{border-left:6px solid var(--verde)}
 .en-pinza.cons .en-watt,.en-pinza.cons .en-tipo{color:var(--rosso)} .en-pinza.fv .en-watt,.en-pinza.fv .en-tipo{color:var(--verde)}
.en-dettaglio{min-height:22px;margin:8px 0;font-weight:700}
.periodi{margin-top:0!important;flex-wrap:nowrap!important;gap:6px!important} .periodi .btn{flex:1 1 auto;min-width:0;padding-left:4px!important;padding-right:4px!important}
.riquadro{margin-top:24px;border:1px solid var(--bordo-card);background:var(--card);border-radius:12px;padding:22px;color:var(--testo2);line-height:1.6}
 dialog{background:var(--card);color:var(--testo);border:1px solid var(--accento);border-radius:12px;padding:22px;width:min(440px,92vw)}
 dialog::backdrop{background:rgba(0,0,0,.7)}
 dialog h3{margin:0 0 6px;text-transform:uppercase;font-size:calc(16px + var(--piu,0px))}
 #voci-menu button[hidden]{display:none!important}
 #voci-scelta h4{margin:16px 0 4px}
 .uv-linguette{display:grid;grid-template-columns:1fr 1fr;gap:8px;background:var(--card);border:1px solid var(--linea);border-radius:16px;padding:8px;margin-bottom:12px}
 .uv-linguette button{display:flex;align-items:center;justify-content:center;gap:10px;flex-wrap:wrap;min-height:48px;padding:10px;border:0;border-radius:11px;background:none;box-shadow:none;color:var(--muto);font-family:inherit;font-weight:800;font-size:calc(16px + var(--piu,0px));text-transform:none;letter-spacing:0;cursor:pointer}
 .uv-linguette button[aria-selected="true"]{background:#f5c016;color:#17150e}
 .uv-linguette em{font-style:normal;font-size:11px;text-transform:uppercase;padding:3px 9px;border-radius:99px;background:#17150e;color:#fff}
 .uv-linguette em[hidden],.uv-foglio[hidden]{display:none}
 .uv-griglia{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,360px),1fr));gap:12px;align-items:start;margin-bottom:12px}
 .uv-griglia>div:not(.riquadro){display:flex;flex-direction:column;gap:12px;min-width:0}
 .uv .riquadro{margin:0} #suoni-tasti>.riquadro{margin-bottom:12px}
 .uv-leva{border-bottom:0} .uv .riga-menu.su .leva-menu i{background:#f5c016}
 .uv-titolino{margin:14px 0 6px} .uv-nota{font-size:calc(13px + var(--piu,0px));margin-top:8px} .uv-esito{margin-top:8px}
 .uv-scelta{display:flex;flex-wrap:wrap;gap:8px}
 .uv-scelta button{flex:1 1 90px;min-height:44px;padding:8px 6px;border:1px solid var(--linea);border-radius:10px;background:var(--fondo);color:var(--testo);font-family:inherit;font-weight:800;font-size:calc(13px + var(--piu,0px));text-transform:none;letter-spacing:0;cursor:pointer}
 .uv-scelta button[aria-pressed="true"],.uv-click button[aria-pressed="true"]{background:#f5c016;border-color:#f5c016;color:#17150e}
 .uv-verso{margin-bottom:8px} .uv-verso button{flex:1 1 120px;min-height:120px;display:flex;flex-direction:column;align-items:center;justify-content:flex-end;gap:10px}
 .uv-verso i{display:block;border:3px solid currentColor;border-radius:8px} .uv-verso .uv-alto{width:44px;height:70px} .uv-verso .uv-largo{width:70px;height:44px}
 .uv-click{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:10px;margin-top:10px}
 .uv-click button{display:flex;flex-direction:column;align-items:flex-start;gap:6px;padding:12px;border:1px solid var(--linea);border-radius:12px;background:var(--fondo);color:var(--testo);font-family:inherit;font-weight:800;text-align:left;text-transform:none;letter-spacing:0;cursor:pointer}
 .uv-click small{font-size:22px;font-weight:300;opacity:.65}
 .uv .rigavpn .stato-d{flex:none}
 .uv .grande-tasto{width:100%} .uv code{display:block;margin-bottom:8px;overflow-wrap:anywhere}
 .riga-menu{display:flex;align-items:stretch;gap:4px;border-bottom:1px solid var(--linea);color:var(--muto)}
 .riga-menu.su{color:var(--testo)}
 .riga-menu.presa{background:var(--scelto);border-radius:8px;border-bottom-color:var(--accento)}
 .presa-menu{flex:none;width:44px;min-height:48px;background:none;border:0;padding:0;cursor:grab;touch-action:none;display:flex;align-items:center;justify-content:center}
 .riga-menu.presa .presa-menu{cursor:grabbing}
 .presa-menu b{display:block;width:18px;height:2px;border-radius:2px;background:var(--muto2);box-shadow:0 -6px 0 var(--muto2),0 6px 0 var(--muto2)}
 .leva-menu{flex:1;display:flex;align-items:center;justify-content:space-between;gap:12px;min-width:0;padding:6px 2px;background:none;border:0;color:inherit;font-family:inherit;font-size:calc(15px + var(--piu,0px));text-align:left;cursor:pointer}
 .leva-menu small{color:var(--muto);font-size:calc(12px + var(--piu,0px))}
 .leva-menu i{flex:none;width:46px;height:26px;border-radius:13px;background:var(--spento);position:relative}
 .leva-menu i::after{content:"";position:absolute;top:3px;left:3px;width:20px;height:20px;border-radius:50%;background:#fff;transition:left .15s}
 .riga-menu.su .leva-menu i{background:var(--verde)} .riga-menu.su .leva-menu i::after{left:23px}
 #suoneria a.btn{text-decoration:none;display:inline-flex;align-items:center}
 #suoneria li{margin:4px 0}
#suoneria .vie{display:grid;gap:8px;margin:12px 0 4px}
#suoneria .via{display:block;width:100%;text-align:left;padding:11px 14px;border:2px solid var(--bordo-btn);border-radius:12px;background:var(--btn);color:var(--testo);font:inherit;cursor:pointer}
#suoneria .via b{display:block} #suoneria .via span{display:block;margin-top:3px;font-size:.9em;color:var(--muto2)}
#suoneria .via[aria-checked="true"]{border-color:var(--accento);background:var(--scelto)}
#suoneria .collegati{margin-bottom:10px}
 .c-grigio{--al:#808791}
 .voce-reg.allarme{border-left:5px solid var(--al);padding-left:8px} .voce-reg.allarme div{color:var(--al);font-weight:700}
 .reg-giorni{margin-top:0} .reg-scelta{display:flex;gap:8px;margin-bottom:10px} .reg-scelta input{flex:1;min-width:0;text-align:center}
 .novita:not(:empty){margin:0 0 12px} .novita>b{display:block;margin-bottom:4px}
 .riga-backup{display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:10px;padding:10px 0;border-bottom:1px solid var(--linea)} .riga-backup .azioni{margin:0}\n#backup code{display:block;overflow-wrap:anywhere;margin:8px 0}\n#avviso .scelta-d{display:flex;align-items:center;gap:10px;margin-top:10px} #avviso .scelta-d input{width:22px;height:22px;flex:none;margin:0}
.scheda-hdmi h3{margin:0 0 14px;padding-bottom:10px;border-bottom:2px solid var(--linea);font-size:calc(16px + var(--piu,0px))}
.scheda-hdmi .associa-lista{margin:0} .scheda-hdmi .modulo+.associa-lista{margin-top:14px} .scheda-hdmi .associa-lista+.modulo{margin-top:12px}
.associa-lista.fila{grid-template-columns:repeat(auto-fit,minmax(170px,1fr))} .sotto-titolo{margin:16px 0 8px;font-weight:800;color:var(--muto2);text-transform:uppercase;font-size:calc(11px + var(--piu,0px))}
#hdmi .btn.grande-tasto{min-width:180px;margin-top:16px}
.nov-riga{display:flex;gap:8px;align-items:flex-start;padding:5px 0;border-bottom:1px solid var(--linea)}
 .nov-tipo{flex:none;width:84px;text-align:center;border-radius:6px;font-size:12px;font-weight:700;padding:2px 0;background:color-mix(in srgb,currentColor 13%,transparent)}
 .agg-trovato{margin:4px 0 10px;padding:14px;border:2px solid var(--verde);border-radius:12px;background:color-mix(in srgb,var(--verde) 14%,transparent);color:var(--verde);font-weight:800;font-size:calc(18px + var(--piu,0px))}
 .btn.verde-pieno,.btn.verde-pieno:hover{background:var(--verde);border-color:var(--verde);color:var(--fondo);font-weight:800}
 #elenco h4{margin:14px 0 0}
 .scelta{display:block;width:100%;text-align:left;margin-top:10px;text-transform:none;font-size:calc(14px + var(--piu,0px));padding:14px}
 .scelta small{display:block;margin-top:4px;font-weight:400;color:var(--muto)}
 .scelta.ok small{color:var(--verde)} .scelta.no small{color:var(--rosso)}
 #chiudi{margin-top:16px}
 .modulo{display:grid;gap:12px;grid-template-columns:repeat(auto-fit,minmax(200px,1fr))}
 .modulo label{display:block;font-size:calc(11px + var(--piu,0px));font-weight:800;color:var(--muto2);text-transform:uppercase}
 .sole-oggi{font-weight:800;font-size:17px} #sole [hidden]{display:none!important}
.modulo input,.modulo select{display:block;width:100%;margin-top:6px;background:var(--campo);color:var(--testo);border:1px solid var(--bordo-btn);border-radius:7px;padding:10px;font:inherit}
 .regola{display:flex;justify-content:space-between;gap:12px;flex-wrap:wrap;align-items:center;border:1px solid var(--bordo-card);background:var(--card);border-radius:12px;padding:16px;margin-top:12px}
 .regola .azioni{align-items:center}
 .generale{display:flex;flex-wrap:wrap;gap:12px;justify-content:space-between;align-items:center}
 #zone{display:grid;grid-template-columns:repeat(auto-fit,minmax(max(min(100%,250px),calc((100% - 46px)/4)),1fr));gap:14px;margin:16px 0}
html[data-colonne="3"] #zone{grid-template-columns:repeat(auto-fit,minmax(max(min(100%,250px),calc((100% - 32px)/3)),1fr))}
#zone .zona .modi{gap:6px} #zone .zona .modi .btn{padding-left:8px;padding-right:8px}
#barra-stanze{display:flex;flex-wrap:wrap;align-items:center;gap:10px;margin:14px 0 0}
#barra-stanze .btn{margin:0}
.per-riga{display:flex;align-items:center;gap:10px}
#barra-stanze .per-riga{margin-left:auto}
.per-riga-monitor{justify-content:flex-start;flex-wrap:wrap;margin:12px 0}
@media (max-width:700px){#barra-stanze .per-riga{display:none}}
#zone>.zona{width:100%;max-width:640px;justify-self:center}
 .zona{min-width:0;display:flex;flex-direction:column;gap:12px;background:var(--card);border:1px solid var(--bordo-card);border-radius:16px;padding:16px}
 .zona.centrale{background:color-mix(in srgb,#f0b90d 17%,var(--card));border:2px solid #f0b90d;padding:15px} .zona.scalda{border-color:#d97706;box-shadow:0 0 0 1px #d97706}
  .filtro{flex-wrap:wrap;margin:14px 0 0} .barra{flex-wrap:wrap;margin:14px 0 0}
 .presa-ordine{touch-action:none;cursor:grab;user-select:none;-webkit-user-select:none;-webkit-touch-callout:none;min-width:40px;min-height:40px}
 .preso{opacity:.65;outline:2px dashed var(--accento);outline-offset:3px;border-radius:14px} .titolo-stanza{display:flex;align-items:center;gap:6px} .titolo-stanza h2{margin:0}
 .stanze-lista.compatta .griglia,.stanze-lista.compatta .blocco-stanza>.muto,.stanze-lista.compatta .senza-stanza{display:none} .stanze-lista.compatta .blocco-stanza{margin:8px 0}
 .testa-stanza{display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:8px;margin-top:8px}
 .posto{display:flex;flex-direction:column;gap:8px;min-width:0} .posto>.c{flex:1}
 .sposta{display:flex;flex-wrap:wrap;gap:6px;align-items:center} .sposta select{flex:1;min-width:0;font:inherit;background:var(--campo);color:var(--testo);border:1px solid var(--bordo-btn);border-radius:7px;padding:8px}
 #voci .dati .btn{display:block;width:100%;margin-top:6px}
 .btn.gelo.on{background:#00e5ff;border-color:#00e5ff;color:#04252b;box-shadow:0 0 8px #00e5ff,0 0 22px rgba(0,229,255,.55)}
 .stato-d.gelo{background:#00e5ff;color:#04252b}
 .spunte{display:flex;flex-wrap:wrap;gap:14px;margin-bottom:14px} .spunte label{display:flex;gap:8px;align-items:center}
 .btn.associa{padding:8px 10px;white-space:nowrap}
 .eta.tardi{color:#f59e0b;font-weight:700}
 .allarme{display:grid;gap:4px;margin-bottom:12px} .allarme .soglia{display:flex;align-items:center;justify-content:flex-end;gap:10px;font-weight:700;text-transform:none} .allarme .soglia select{width:auto;min-width:140px} .allarme select:disabled{opacity:.45}
 .allarmi input{width:26px;min-width:0;height:26px;padding:0;margin:0;flex:none;accent-color:#f0b90d} .allarmi small{display:block;font-weight:400;color:var(--muto)}
 optgroup{font-weight:800;font-style:normal;color:var(--testo);background:var(--card)}
 .trovati{max-height:55vh;overflow:auto;margin:8px 0} .trovati h4{margin:12px 0 4px;color:#d99a06;text-transform:uppercase} .trovati div{display:flex;justify-content:space-between;gap:12px;padding:7px 0;border-bottom:1px solid var(--linea)} .trovati small{color:var(--muto);white-space:nowrap}
 .griglia.g-valvole{grid-template-columns:repeat(auto-fill,minmax(min(100%,270px),330px))}
.c.vc{display:flex;flex-direction:column;gap:12px;padding:14px 14px 10px;border-radius:20px}
.vc-testa{display:flex;align-items:flex-start;gap:8px} .vc-testa>div:first-child{flex:1;min-width:0;overflow-wrap:anywhere} .vc-testa .nome{font-size:calc(17px + var(--piu,0px));font-weight:800;line-height:1.25}
.vc-sotto{margin-top:2px;font-size:calc(12px + var(--piu,0px));color:var(--muto);white-space:pre-wrap}
.vc-quadrante{--col:var(--muto);position:relative;width:150px;height:150px;margin:auto;border-radius:50%;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:5px;text-align:center;flex:none;
  background:radial-gradient(closest-side,color-mix(in srgb,var(--col) 17%,transparent) 0%,color-mix(in srgb,var(--col) 7%,transparent) 80%,transparent 81%)}
.vc-quadrante[data-stato="si"]{--col:var(--verde)} .vc-quadrante[data-stato="no"]{--col:var(--rosso)} .vc-quadrante[data-stato="moto"]{--col:#f08000}
.vc-arco{position:absolute;inset:0;border-radius:50%;background:conic-gradient(var(--col) calc(var(--p)*1%),var(--linea) 0);
  -webkit-mask:radial-gradient(farthest-side,transparent calc(100% - 11px),#000 calc(100% - 10px));mask:radial-gradient(farthest-side,transparent calc(100% - 11px),#000 calc(100% - 10px))}
.vc-quadrante[data-stato="moto"] .vc-arco{background:conic-gradient(transparent 0,var(--col) 33%,var(--linea) 33%);animation:vc-gira 1.6s linear infinite}
@keyframes vc-gira{to{transform:rotate(1turn)}} @media (prefers-reduced-motion:reduce){.vc-quadrante[data-stato="moto"] .vc-arco{animation:none}}
.vc-icona{color:var(--col);line-height:0} .vc-icona svg{width:34px;height:34px}
.vc-quadrante b{max-width:120px;color:var(--col);font-size:19px;font-weight:800;letter-spacing:.05em;line-height:1.15}
.vc-guai{font-size:calc(12px + var(--piu,0px));font-weight:700;color:var(--rosso);text-align:center;overflow-wrap:anywhere}
.valv-tasti{display:flex;flex-wrap:wrap;gap:8px} .valv-tasti .btn{flex:1 1 96px;min-width:0;white-space:nowrap;padding-left:4px!important;padding-right:4px!important}
.vc-piede{display:flex;justify-content:space-between;align-items:center;gap:8px;min-height:18px;border-top:1px solid var(--linea);padding-top:8px;font-size:calc(12px + var(--piu,0px));color:var(--muto)} .vc-piede .rosso-t{color:var(--rosso);font-weight:700}
 .c.grande{grid-column:1/-1} @media (min-width:640px){.c.grande{grid-column:span 2}}
 .luci-scheda{display:grid;gap:12px;padding:10px 14px;flex-basis:100%;order:4} .luci-scheda label{display:grid;gap:4px;font-weight:700;text-transform:none}
 input.arcobaleno{-webkit-appearance:none;appearance:none;height:30px;border-radius:15px;background:linear-gradient(90deg,#f00,#ff0,#0f0,#0ff,#00f,#f0f,#f00)}
 input.arcobaleno::-webkit-slider-thumb{-webkit-appearance:none;width:30px;height:30px;border-radius:50%;background:#fff;border:3px solid #222;cursor:pointer}
 input.arcobaleno::-moz-range-thumb{width:24px;height:24px;border-radius:50%;background:#fff;border:3px solid #222;cursor:pointer}
 .all-stato{text-align:center} .all-scritta{font-size:24px;font-weight:800;margin-bottom:6px;color:var(--al)}
 .c-turchese,[data-colore="turchese"]{--al:#0f9f9a} .c-verde,[data-colore="verde"]{--al:#3fae49} .c-rosso,[data-colore="rosso"]{--al:#d9293f} .c-blu,[data-colore="blu"]{--al:#2f7de1} .c-viola,[data-colore="viola"]{--al:#8b5cf6} .c-arancio,[data-colore="arancio"]{--al:#e8850c}
 .all-stato{border:2px solid var(--al,var(--linea))}
 .al-cerchio{width:176px;height:176px;margin:8px auto 14px;border-radius:50%;border:7px dotted var(--al);display:flex;align-items:center;justify-content:center;color:var(--al);background:color-mix(in srgb,var(--al) 10%,transparent)}
 .segno-al{display:flex}
 /* inserito: anello al neon che gira, il disegno al centro resta fermo */
 [data-fase="inserito"] .al-cerchio{position:relative;border:9px solid color-mix(in srgb,var(--al) 22%,transparent);background:color-mix(in srgb,var(--al) 14%,transparent);filter:drop-shadow(0 0 7px var(--al)) drop-shadow(0 0 16px var(--al))}
 [data-fase="inserito"] .al-cerchio::before{content:"";position:absolute;inset:-9px;border-radius:50%;background:conic-gradient(transparent 0 15%,var(--al) 70%,#fff 96%,transparent 100%);-webkit-mask:radial-gradient(farthest-side,transparent calc(100% - 10px),#000 calc(100% - 9px));mask:radial-gradient(farthest-side,transparent calc(100% - 10px),#000 calc(100% - 9px));animation:gira 1.4s linear infinite}
 [data-fase="uscita"] .al-cerchio,[data-fase="entrata"] .al-cerchio{animation:batte 1s ease-in-out infinite}
 [data-fase="allarme"] .al-cerchio{background:var(--al);color:#fff;animation:batte .6s ease-in-out infinite}
 @keyframes batte{50%{transform:scale(.92);opacity:.6}}
 .al-apri{display:flex;justify-content:space-between;align-items:center;width:100%;margin-top:14px;padding:16px 18px;border-radius:12px;border:2px solid var(--bordo-card);background:var(--card);color:var(--testo);font:inherit;font-weight:800;text-transform:uppercase;letter-spacing:1px;cursor:pointer}
 .al-apri:disabled{opacity:.4;cursor:default} .al-bloccate{text-align:center;margin-top:8px} #al-impostazioni[hidden]{display:none}
 .all-stato[data-fase="allarme"]{background:#b51f33;border-color:#ff5b6e;color:#fff}
 [data-fase="allarme"] .all-scritta{color:#fff;font-size:38px;letter-spacing:4px} [data-fase="allarme"] .muto{color:#ffe3e6;font-weight:700}
 [data-fase="allarme"] .al-cerchio{background:#fff;border-color:#fff;color:#b51f33}
 [data-fase="allarme"] .al-giro{background:var(--card)} [data-fase="allarme"] .al-nome{color:#fff}
 .al-scattati h3{margin:16px 0 8px}
 .al-scheda{display:flex;gap:14px;align-items:center;padding:14px;margin-bottom:8px;border-radius:12px;background:var(--card);border:2px solid var(--bordo-card)}
 .al-scheda.viva{border-color:#d9293f;background:color-mix(in srgb,#d9293f 18%,var(--card))} .al-scheda>.segno-al{color:#d9293f}
 .al-griglia{display:grid;grid-template-columns:repeat(auto-fill,minmax(100px,1fr));gap:8px} #al-riquadri h3{margin:18px 0 8px}
 .al-testata{display:flex;justify-content:space-between;align-items:center;margin:18px 0 8px} .al-testata h3{margin:0!important} .btn.al-ordina{padding:6px 12px;font-size:12px}
 .al-zona{align-self:stretch;text-align:center;font-weight:800;font-size:12px;text-transform:uppercase;padding:0 2px 6px;border-bottom:1px solid var(--al);overflow-wrap:anywhere}
 .al-griglia.ordina .al-tessera{touch-action:none;cursor:grab;border-style:dashed;user-select:none;-webkit-user-select:none}
 .al-tessera.preso{transform:scale(1.07);box-shadow:0 10px 24px #0009;border-style:solid;cursor:grabbing}
 .al-tessera{display:flex;flex-direction:column;align-items:center;gap:6px;padding:8px 6px 10px;border-radius:12px;border:2px solid var(--al);background:color-mix(in srgb,var(--al) 16%,var(--card));color:var(--testo);font:inherit;cursor:pointer;min-width:0}
 .al-tessera.ritardo{--al:#e8850c} .al-scheda.ritardo{border-color:#e8850c;background:color-mix(in srgb,#e8850c 20%,var(--card))} .al-scheda.ritardo>.segno-al{color:#e8850c}
 [data-fase="entrata"] .al-giro{background:var(--card)}
 [data-fase="uscita"].all-stato,[data-fase="entrata"].all-stato{background:color-mix(in srgb,#e8850c 14%,var(--card))}
 .al-tessera.verde{--al:#3fae49} .al-tessera.rosso{--al:#d9293f} .al-tessera.escluso{--al:#f0b90d} .al-tessera.ignoto{--al:#808894}
 .al-tessera>.segno-al{color:var(--al)} .al-tessera small{font-weight:800;text-transform:uppercase;font-size:11px;text-align:center} .al-tessera .al-nome{text-align:center;max-width:100%}
 .al-tessera:disabled{cursor:default;color:var(--testo)}
 dialog.al-aperti{width:min(420px,calc(100vw - 24px));max-height:calc(100vh - 40px);overflow:auto}
 .al-pronto{margin-top:12px;padding:12px;border-radius:12px;border:2px solid #d9293f;background:color-mix(in srgb,#d9293f 10%,transparent)}
 .al-testa{display:flex;gap:12px;align-items:center;margin-bottom:10px} .al-testa>.segno-al{color:#d9293f}
 .al-due{display:grid;grid-template-columns:1fr 1fr;gap:8px} dialog.al-aperti>.al-due{margin-top:16px}
 .al-pronto .btn{white-space:normal} .btn.al-si.scelto{background:#3fae49;border-color:#3fae49;color:#fff} .btn.al-no.scelto{background:#f0b90d;border-color:#f0b90d;color:#111}
 .al-tasti{display:flex;flex-wrap:wrap;justify-content:center;gap:18px 12px;margin-top:18px}
 .al-tondo{width:96px;background:none;border:0;padding:0;color:inherit;font:inherit;cursor:pointer;display:flex;flex-direction:column;align-items:center;gap:8px}
 .al-giro{width:70px;height:70px;border-radius:50%;border:3px solid var(--al);color:var(--al);display:flex;align-items:center;justify-content:center}
 .al-tondo.att .al-giro{background:var(--al);color:#fff;box-shadow:0 0 0 5px color-mix(in srgb,var(--al) 30%,transparent)}
 .al-tondo:active .al-giro{transform:scale(.93)} .al-tondo:disabled{opacity:.35;cursor:default}
 .al-nome{font-size:13px;font-weight:700;overflow-wrap:anywhere}
 .al-modo{border-left:5px solid var(--al);border-radius:8px;padding:10px 12px;margin-bottom:14px;background:color-mix(in srgb,var(--al) 7%,transparent);display:grid;gap:8px}
 .al-modo .btn{justify-self:start}
 .btn.grande-tasto{padding:16px 22px;font-size:15px} .all-sensore{padding:10px 0;border-bottom:1px solid var(--linea);display:grid;gap:8px} .all-salva{align-items:center;margin:14px 0}
 input.cursore{width:100%;height:36px;padding:0;accent-color:#f0b90d} input.tinta{width:100%;height:48px;padding:3px;cursor:pointer}
 #shelly-stato{display:flex;align-items:center;gap:10px;margin:8px 0} #shelly-stato.errore{color:var(--rosso);font-weight:700} #shelly .scelta-d small{display:block;font-weight:400;color:var(--muto2)} #shelly .modulo{margin-bottom:12px}
 .voce-salute{display:grid;grid-template-columns:36px minmax(0,1fr) auto;gap:12px;align-items:center;padding:14px 0;border-bottom:1px solid #8883} .voce-salute:last-child{border-bottom:0}
 .voce-salute .simbolo{font-size:26px;text-align:center} .voce-salute small{display:block;color:var(--muto2);line-height:1.4;font-size:calc(12px + var(--piu,0px))}
 .titolo-orari{display:flex;justify-content:space-between;align-items:center;gap:10px;flex-wrap:wrap} .titolo-orari h3{margin:0}
 .filtri{display:flex;flex-wrap:wrap;gap:8px;margin:0 0 14px} #registro h3.giorno{margin:14px 0 4px} #registro h3.giorno:first-child{margin-top:0}
 .voce-reg{display:grid;grid-template-columns:auto 24px minmax(0,1fr);gap:10px;align-items:baseline;padding:9px 0;border-bottom:1px solid #8883;line-height:1.4;overflow-wrap:anywhere}
 .voce-reg time{color:var(--muto2);font-size:calc(12px + var(--piu,0px));font-variant-numeric:tabular-nums} .voce-reg.avvisi div{color:var(--rosso);font-weight:700}
 .guasto{background:#c0283f;color:#fff;border-radius:12px;padding:10px 14px;font-weight:700;line-height:1.4;text-align:center}
 details.al-tendina>summary{display:flex;align-items:center;gap:10px;min-height:44px;cursor:pointer;list-style:none;font-weight:800}
details.al-tendina>summary::-webkit-details-marker{display:none}
details.al-tendina>summary::after{content:"▾";font-size:18px;color:var(--muto2);flex:none}
details.al-tendina[open]>summary::after{content:"▴"}
details.al-tendina>summary .al-titolo{flex:1;min-width:0}
details.al-tendina>summary small{color:var(--muto2);font-weight:700;text-align:right}
details.al-tendina.riquadro>summary .al-titolo{text-transform:uppercase;letter-spacing:.04em;font-size:calc(14px + var(--piu,0px))}
details.al-tendina.riquadro{padding-top:8px;padding-bottom:8px}
details.al-tendina.riquadro[open]{padding-bottom:16px}
details.al-tendina.al-gruppo,details.al-tendina.al-modo{display:block;border:1px solid var(--bordo-card);border-radius:12px;padding:2px 12px;margin:8px 0}
details.al-tendina.al-gruppo[open],details.al-tendina.al-modo[open]{padding-bottom:12px}
.al-tutti{margin-top:6px} .al-suono{display:flex;gap:8px;align-items:stretch} .al-suono .scelta-d{flex:1} .al-suono .btn{flex:none}
.al-suoni[hidden]{display:none}
.associa-lista{display:grid;gap:8px;margin:12px 0} .scelta-d{display:flex;align-items:center;gap:12px;min-height:52px;padding:6px 14px;border:1px solid var(--bordo-card);border-radius:12px;cursor:pointer}
 .scelta-d[hidden]{display:none} #avviso .associa-lista input{width:26px;min-width:0;padding:0;margin:0;height:26px;flex:none;margin:0;accent-color:#f0b90d} .scelta-d:has(input:checked){border-color:#f0b90d;background:color-mix(in srgb,#f0b90d 14%,transparent)}
 .scelta-d span{flex:1;font-weight:700} .scelta-d:has(input:disabled){opacity:.55;cursor:default} .spunte label:has(input:disabled){opacity:.55} .associa-lista .modulo{margin:0}
 .riassunto{font-weight:700;line-height:1.5;margin:4px 0}
 .zona .capo{display:flex;flex-direction:column;justify-content:flex-start;align-items:center;text-align:center;gap:8px;min-height:74px;position:relative}
.zona .capo .nome{min-height:30px;display:flex;align-items:center;justify-content:center;padding:0 46px}
.zona .capo .btn.associa{position:absolute;top:-6px;right:-6px;width:42px;height:42px;min-height:42px;padding:0;margin:0;display:flex;align-items:center;justify-content:center;font-size:28px;font-weight:500;line-height:1}
 .zona>.muto,.zona>.azioni{text-align:center;justify-content:center}
 .manopola{width:100%;max-width:440px;margin:0 auto}
 .manopola svg{display:block;width:100%;height:auto;user-select:none;-webkit-user-select:none}
 .manopola .pomello{cursor:grab}
 .manopola.ferma svg{cursor:default;opacity:.55}
 .manopola .binario{fill:none;stroke:var(--pallino);stroke-width:22;stroke-linecap:round}
 .manopola .pieno{fill:none;stroke-width:22;stroke-linecap:round}
 .manopola .pomello{fill:#fff;stroke-width:7}
 .manopola .segno-ora{fill:var(--testo);stroke:var(--card);stroke-width:2}
 .manopola .voluta{fill:var(--testo);font-size:62px;font-weight:800}
 .manopola.ferma .voluta{font-size:44px}
 .manopola .piccolo{fill:var(--muto);font-size:17px;font-weight:700}
 .manopola .umido{fill:var(--muto);font-size:17px;font-weight:700}
 .manopola .attuale{fill:var(--muto);font-size:22px;font-weight:700}
 .frecce{display:flex;justify-content:center;gap:56px;margin-top:-6px}
 .frecce .btn{width:72px;height:72px;border-radius:50%;font-size:34px;line-height:1;padding:0;touch-action:manipulation;user-select:none;-webkit-user-select:none;-webkit-touch-callout:none}
/* stili del termostato: ogni scheda porta i suoi colori, chiari o scuri che siano il tema intorno */
 .zona.st{--testo:#eef3fd;--testo2:#cdd6ea;--muto:#8e9cbc;--muto2:#a8b5d2;--accento:#ffc857;--scelto:#2d2713;--card:#182238;--card2:#1d2943;--btn:#25314f;--bordo-btn:#31416a;--bordo-card:#273453;--campo:#0f1628;--pallino:#27344f;--spento:#3c4a6c;--linea:#222d48;--verde:#45d995;--rosso:#ff7184;color:var(--testo);color-scheme:dark;border-color:var(--bordo-card)}
 .zona.st.st-iride{background:radial-gradient(120% 70% at 50% 0%,#1d2742 0%,#0b111f 55%,#070a13 100%)}
 .zona.st.st-sfera{background:radial-gradient(110% 70% at 50% 34%,#1b2646 0%,#0b111f 60%,#070a13 100%)}
 .zona.st.st-colonna{background:#05070d;--btn:#121a2e;--bordo-btn:#33416a}
 .zona.st.st-cifra{background:#0d0f1a}
 .zona.st.st-giornata{background:#0b111f}
 .zona.st.st-righello{background:#1a1d23;--btn:#2b2f38;--bordo-btn:#444a57;--card:#242830;--bordo-card:#343945}
 .zona.st.st-quadrante{background:radial-gradient(100% 60% at 50% 38%,#10284a 0%,#0a1830 55%,#071020 100%);--btn:#152846;--bordo-btn:#3a4d70;--bordo-card:#1d3053}
 .zona.st.st-minimal{background:#fdf8f1;--testo:#2b1d12;--testo2:#4a3a2c;--muto:#6f5f50;--muto2:#5c4d40;--accento:#b84a06;--scelto:#fbe4cc;--card:#fffdf9;--card2:#fffdf9;--btn:#fffdf9;--bordo-btn:#e4d6c6;--bordo-card:#eadfd2;--campo:#fff;--pallino:#efe7dd;--spento:#cfc3b4;--linea:#eadfd2;--verde:#067a40;--rosso:#c4173a;color-scheme:light}
 .zona.st.st-minimal.centrale{background:#fff2d9}
 .zona.st.scalda{border-color:#d97706}
 .zona.st .btn.giallo{background:linear-gradient(180deg,#ffd784,#f6b53d);border-color:transparent;color:#231903}
 .zona.st.st-minimal .btn.giallo{background:#fbd5ac;color:#2b1d12;box-shadow:none}
 .zona.st.st-minimal .stato-d.si{background:#cdefd3;color:#10602a} .zona.st.st-minimal .stato-d.no{background:#efe7dd;color:#5c4d40}
 .zona.st.st-minimal .stato-d.ko{background:#fbdde2;color:#9b1030} .zona.st.st-minimal .stato-d.allerta{background:#fde3c4;color:#8a4300} .zona.st.st-minimal .stato-d.moto{background:#fde3c4;color:#8a4300}
/* i disegni */
 .manopola.q text{fill:var(--testo);font-weight:600} .manopola.q text.q-t{fill:var(--testo)} .manopola.q text.q-m{fill:var(--muto2)}
 .manopola.q text.q-a{fill:var(--caldo)} .manopola.q text.q-b{fill:#fff} .manopola.q text.q-l{fill:#ffb12b} .manopola.q text.q-g{fill:#ffc857}
 .manopola.q text.q-acceso{filter:drop-shadow(0 0 7px rgba(255,160,30,.75))}
 .manopola.q text.q-ombra{fill:#fff;filter:drop-shadow(0 2px 6px rgba(0,0,0,.75))}
 .manopola.q .q-pomello{fill:#fff;stroke:#ffc857;stroke-width:5;cursor:grab;filter:drop-shadow(0 2px 5px rgba(0,0,0,.55))}
 .manopola.q .q-lancetta{filter:drop-shadow(0 0 6px #ff3b30)}
 .manopola.q .q-nastro{transition:transform .25s cubic-bezier(.2,.8,.3,1)}
 .manopola.q svg.q-lato{touch-action:pan-y;cursor:grab}
 .manopola.q .frecce{gap:48px;margin-top:8px;align-items:center}
 .manopola.q .onda1{opacity:.6;animation:q-onda 9s linear infinite} .manopola.q .onda2{animation:q-onda 5s linear infinite}
 .manopola.q .bolla{opacity:0;animation:q-bolla 4.5s ease-in infinite}
 .manopola.q .macchia1{animation:q-macchia1 11s ease-in-out infinite} .manopola.q .macchia2{animation:q-macchia2 14s ease-in-out infinite} .manopola.q .macchia3{animation:q-macchia3 17s ease-in-out infinite}
@keyframes q-onda{to{transform:translateX(-300px)}}
@keyframes q-bolla{0%{transform:translateY(0);opacity:0}20%{opacity:.75}100%{transform:translateY(-120px);opacity:0}}
@keyframes q-macchia1{50%{transform:translate(70px,50px)}} @keyframes q-macchia2{50%{transform:translate(-80px,-45px)}} @keyframes q-macchia3{50%{transform:translate(50px,-90px)}}
@media (prefers-reduced-motion:reduce){.manopola.q *{animation:none!important;transition:none!important}}
/* colonna: un unico blocco verticale, tasti squadrati */
 .zona.st.st-colonna .frecce .btn,.zona.st.st-cifra .frecce .btn{border-radius:22px}
 .zona.st.st-colonna .frecce .btn:last-of-type{background:var(--tasto-caldo,#ff9a2e);color:#0a0d15;border-color:transparent}
 .zona.st.st-cifra .frecce .btn{background:rgba(255,255,255,.14);border-color:transparent;color:#fff;width:104px} .zona.st.st-cifra .frecce .btn:last-of-type{background:#fff;color:#14161f}
 .zona.st.st-cifra .frecce{gap:12px}
 .zona.st.st-righello .manopola .frecce .btn{background:radial-gradient(circle at 35% 28%,#59606f,#262a33 70%);border:4px solid #2b2f38;color:#fff;box-shadow:0 10px 20px rgba(0,0,0,.5)}
 .zona.st.st-quadrante .manopola .frecce .btn{background:linear-gradient(160deg,#24395c,#132440);border-color:#45597f;color:#fff}
/* minimal: i tasti stanno nel riquadro della temperatura impostata */
 .manopola.q-minimal .frecce{background:#fde8d2;border-radius:22px;padding:12px;margin:2px 0 0;justify-content:space-between;gap:8px}
 .zona.st.st-minimal .manopola .frecce .btn{background:#fff9f2;border:1px solid #efd5bd;color:#2b1d12;box-shadow:none;width:58px;height:58px;min-width:58px;min-height:58px;flex:none}
 .min-centro{display:flex;flex-direction:column;align-items:center;flex:1;min-width:0;text-align:center;line-height:1.15}
 .min-centro span{font-size:14px} .min-centro b{font-size:42px;font-weight:800;color:#c24e08;letter-spacing:-1px}
 .min-caselle{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:10px;margin-top:10px}
 .min-casella{display:flex;flex-direction:column;align-items:center;gap:5px;padding:10px 4px;border:1px solid #eadfd2;border-radius:16px;background:#fffdf9;min-width:0;text-align:center}
 .min-casella>span:first-child{font-size:14px} .min-casella b{font-size:24px;font-weight:800} .min-casella .stato-d{white-space:normal}
 .zona.st-minimal>.collegati{display:none}
/* quanto spazio prendono nell'app: in verticale disegni grandi, di lato la scheda e alta come quella di sempre */
 .manopola.q svg{max-width:calc(var(--alta-max,2000px)*var(--prop,1));margin:0 auto}
 @media (max-width:520px) and (orientation:portrait){
  html[data-tocco] #zone .manopola.q{max-width:270px}
  html[data-tocco] #zone .manopola.q-giornata,html[data-tocco] #zone .manopola.q-minimal{max-width:310px}
  html[data-tocco] #zone .zona.st-cifra .frecce .btn{width:100px;border-radius:18px}
 }
 @media (max-height:520px) and (orientation:landscape){
  html[data-app] #zone .manopola.q{max-width:none;--alta-max:112px}
  html[data-app] #zone .manopola.q .frecce{margin-top:2px}
  html[data-app] #zone .manopola.q-minimal{--alta-max:52px}
  html[data-app] #zone .manopola.q-minimal .frecce{margin:2px auto 0;padding:5px;max-width:240px;gap:4px;border-radius:14px}
  html[data-app] #zone .manopola .min-centro span,html[data-app] #zone .manopola .min-caselle{display:none}
  html[data-app] #zone .manopola .min-centro b{font-size:26px}
 }
 @media (max-height:380px) and (orientation:landscape){
  html[data-app] #zone .manopola.q{--alta-max:86px}
  html[data-app] #zone .manopola.q-minimal{--alta-max:44px}
  html[data-app] #zone .manopola .min-centro b{font-size:22px}
 }
 @media (min-height:521px) and (max-height:640px) and (orientation:landscape){
  html[data-app] #zone .manopola.q{max-width:none;--alta-max:142px}
  html[data-app] #zone .manopola.q .frecce{margin-top:2px}
  html[data-app] #zone .manopola.q-minimal{--alta-max:60px}
  html[data-app] #zone .manopola.q-minimal .frecce{margin:2px auto 0;padding:6px;max-width:260px}
  html[data-app] #zone .manopola .min-caselle{display:none}
 }
/* le anteprime in Aspetto */
 .temi.stili-termo{grid-template-columns:repeat(auto-fill,minmax(150px,1fr))}
 .tema.stile-termo{display:flex;flex-direction:column;gap:8px;padding:10px;justify-content:space-between}
 .anteprima-termo{pointer-events:none;text-transform:none;font-weight:400;margin:0;padding:8px;border-radius:12px;flex:1;display:flex;flex-direction:column;justify-content:center}
 .anteprima-termo.zona{gap:4px;padding:8px}
 .anteprima-termo .min-centro b{font-size:22px} .anteprima-termo .min-centro span{font-size:10px} .anteprima-termo .min-casella b{font-size:14px} .anteprima-termo .min-casella span{font-size:9px;letter-spacing:-.2px}
 .anteprima-termo .min-caselle{gap:4px;margin-top:6px} .anteprima-termo .min-casella{padding:6px 2px;gap:2px} .anteprima-termo .min-casella .stato-d{padding-left:4px;padding-right:4px}
 .anteprima-termo .manopola.q-minimal .frecce{padding:4px}
 #editor h3{margin-top:18px}
 .regola .scritte{flex:1 1 100%;min-width:0}
 .regola .capo{display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:8px;margin-bottom:10px}
 .pezzi{display:flex;flex-wrap:wrap;align-items:center;gap:8px;margin-bottom:8px}
 .pezzo{display:inline-flex;align-items:center;gap:7px;border-radius:10px;padding:7px 12px;font-weight:700;font-size:calc(13px + var(--piu,0px));color:#fff;max-width:100%;overflow-wrap:anywhere}
 .pezzo.quando{background:#1d5fa8} .pezzo.accendi{background:#08773f} .pezzo.spegni{background:#5f6673}
 .pezzo.scenario{background:#6a4bb0} .pezzo.telegram{background:#1f7fa6} .pezzo.temperatura{background:#b85c06}
 @media(max-width:520px){.regola .leva{flex:1 0 100%}}
 .segno{flex:none} .freccia{font-weight:800;color:var(--muto)}
 .crono .rigafascia{border:1px solid var(--linea);border-radius:12px;padding:12px;margin:10px 0}
 .gg-giorni{display:grid;grid-template-columns:repeat(7,minmax(0,1fr));gap:4px;margin-bottom:6px;max-width:420px}
 .gg-giorni.rapidi{grid-template-columns:repeat(3,minmax(0,1fr));margin-bottom:10px}
 .gg{min-width:0;padding:10px 0;border-radius:8px;border:1px solid var(--linea);background:none;color:var(--muto2);font-family:inherit;font-size:calc(12px + var(--piu,0px)*.5);font-weight:800;cursor:pointer}
 .gg.on{background:#f0b90d;border-color:#f0b90d;color:#181a20} .rapidi .gg{padding:6px 0}
 .modulo.gg-campi{display:grid;grid-template-columns:repeat(3,minmax(0,1fr)) auto;gap:8px;align-items:end;max-width:420px}
 .zona .capo .destra{display:flex;align-items:center;gap:8px} .btn.ingranaggio{width:40px;height:40px;padding:0;font-size:20px;line-height:1}
 .spiega{margin-top:8px} .anteprima-fasce{margin-top:10px;max-height:40vh;overflow:auto;font-weight:700;line-height:1.8}
 .gg-campi>*{min-width:0} .gg-campi input{width:100%;box-sizing:border-box}
 @media(max-width:520px){.modulo.gg-campi{grid-template-columns:repeat(2,minmax(0,1fr))}.gg-campi>.btn{justify-self:end}}
 .settimana{margin:14px 0;max-width:520px} .gg-riga{display:flex;align-items:center;gap:8px;margin-bottom:4px} .gg-riga>span{width:34px;font-size:12px;color:var(--muto)}
 .gg-barra{position:relative;flex:1;height:14px;border-radius:4px;background:var(--pallino);overflow:hidden} .gg-barra i{position:absolute;top:0;bottom:0}
 .gg-ore{display:flex;justify-content:space-between;margin-left:42px;font-size:11px;color:var(--muto)}
 @media(max-width:520px){.regola .leva{flex:1 0 100%}}
 .segno{flex:none} .freccia{font-weight:800;color:var(--muto)}
 .modulo.rigazione{display:grid;grid-template-columns:2fr 1fr auto;gap:10px;align-items:end;margin:12px 0}
 @media(max-width:520px){.modulo.rigazione{grid-template-columns:1fr auto}.rigazione>:first-child{grid-column:1/-1}.rigazione>.btn{grid-column:2}}
 .cal-griglia{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(320px,100%),1fr));gap:14px;margin:6px 0 14px;max-width:920px}
 .cal-blocco{border:1px solid var(--linea);border-radius:14px;padding:14px;min-width:0} .cal-blocco h4{margin:0 0 10px}
 .cal-blocco .modulo.rigarele{border:0;padding:0;margin:0 0 10px}
 .cal-gruppo{display:block;color:var(--muto);text-transform:uppercase;font-weight:700;margin:8px 0 6px}
 .cal-tempi{display:grid;grid-template-columns:repeat(auto-fill,minmax(68px,1fr));gap:8px} .cal-tempi .btn{min-height:44px;padding:8px 4px;margin:0;white-space:nowrap}
 .cal-frase{margin-top:12px} #caldaia-r .azioni{align-items:center}
 .modulo.rigarele{display:flex;align-items:flex-end;gap:10px;margin:10px 0;padding:12px;border:1px solid var(--linea);border-radius:12px;max-width:920px}
 .rigarele>*{min-width:0;flex:1 1 0} .rigarele>:first-child{flex-grow:1.4} .rigarele [hidden]{display:none}
 .rigarele select{text-overflow:ellipsis;height:44px} .rigarele>.btn{flex:0 0 44px;width:44px;height:44px;padding:0;font-size:18px}
 @media(max-width:620px){.modulo.rigarele{flex-wrap:wrap}.rigarele>:first-child{flex:1 1 calc(100% - 54px)}.rigarele>.btn{order:1}.rigarele>label:not(:first-child),.rigarele>div:not(:first-child){order:2;flex:1 1 40%}}
 .rigazione>*{min-width:0} .rigazione select{width:100%} .rigazione [hidden]+.btn{grid-column:3}
.quali-gradi{grid-column:1/-1;display:grid;grid-template-columns:repeat(auto-fill,minmax(190px,1fr));gap:4px 16px;align-items:start}
.quali-gradi label.scelta-d{display:flex;margin:0;text-transform:none;color:inherit;font-size:calc(15px + var(--piu,0px))}
.quali-gradi>b{grid-column:1/-1;margin-top:6px} .quali-gradi[hidden]{display:none}
.quali-gradi input{width:22px;min-width:0;height:22px;flex:none;margin:0;padding:0;accent-color:#f0b90d} .quali-gradi small{display:block;font-weight:400;color:var(--muto2)}
 .regola.modificando{border-color:#f0b90d;box-shadow:0 0 0 1px #f0b90d}
 .leva{display:flex;align-items:center;gap:9px;background:none;border:0;padding:0 8px 0 0;min-width:150px;cursor:pointer;color:var(--rosso);font-family:inherit;font-size:calc(12px + var(--piu,0px));font-weight:800;text-transform:uppercase}
 .leva i{width:46px;height:24px;border-radius:20px;background:var(--rosso-bordo);position:relative}
 .leva i::after{content:"";position:absolute;width:18px;height:18px;border-radius:9px;background:#fff;top:3px;left:3px;transition:left .15s}
 .leva.on{color:var(--verde)} .leva.on i{background:#00a857} .leva.on i::after{left:25px}
 .riquadro.generale.barra{justify-content:flex-start;gap:12px;padding:10px 14px}
 .barra .leva{min-width:0;padding:0;flex:none;min-height:40px}
 .seg{display:flex;flex:none;border:1px solid var(--bordo-btn);border-radius:10px;overflow:hidden;background:var(--campo)}
 .seg button{border:0;background:none;color:var(--testo);font-family:inherit;font-weight:700;font-size:calc(12px + var(--piu,0px));padding:0 14px;min-height:40px;white-space:nowrap;cursor:pointer}
 .seg button.si{background:#f5c016;color:#17150e}
 .barra .btn.gelo{margin:0 0 0 auto;min-height:40px;padding:0 12px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;min-width:0;text-transform:none}
 .barra .fiammetta{font-size:18px;flex:none} .barra .corto{display:none}
 .barra .avviso-caldaia{flex:0 0 100%;color:var(--rosso);font-weight:800}
 @media(max-width:620px){.riquadro.generale.barra{gap:6px;padding:10px 8px} .barra .leva span,.barra .lungo{display:none} .barra .corto{display:inline} .seg button{padding:0 9px} .barra .btn.gelo{padding:0 8px}}
 .barra .avviso-caldaia:empty{display:none}
 #avviso.pericolo{border-color:var(--rosso-bordo)}
 #avviso h3 span{color:var(--accento)} #avviso.pericolo h3 span{color:var(--rosso)}
 #avviso p{margin:10px 0 0;line-height:1.55;color:var(--testo2)}
 #avviso input{width:100%;margin-top:14px;background:var(--campo);color:var(--testo);border:1px solid var(--bordo-btn);border-radius:7px;padding:11px;font:inherit}
 #avviso .azioni{justify-content:flex-end;margin-top:20px}
 #avviso .btn{min-width:110px}
 .btn.rosso{background:#c02c48;border-color:#c02c48;color:#fff}
 .riquadro h3{margin:0 0 8px;font-size:calc(15px + var(--piu,0px));text-transform:uppercase;color:var(--testo)}
 .riquadro a{color:var(--accento)}
 .riquadro ol{padding-left:20px;margin:10px 0} .riquadro li{margin:7px 0}
 .passi{display:flex;gap:8px;margin:18px 0 0}
 .passi i{flex:1;height:5px;border-radius:3px;background:var(--linea)} .passi i.fatto{background:var(--accento)}
 .riquadro .azioni{margin-top:18px}
 #esito{margin-top:14px;color:var(--accento)} #esito.errore{color:var(--rosso)}
 #wifi li{margin:8px 0;line-height:1.5} #wifi ol{padding-left:20px} #wifi .azioni{justify-content:flex-end;margin-top:18px}
 #voci .dati{margin-top:10px;font-family:monospace;overflow-wrap:anywhere;line-height:1.6}
 #menu .btn{display:block;width:100%;margin-top:10px;padding:13px}
 .t-tessere{justify-content:flex-start;gap:12px}
 .t-tessere .nome{line-height:1.3}
 .sotto{display:flex;flex-direction:column;gap:6px;flex:1}
 .sotto .fondo{margin-top:auto;padding-top:6px}
 .rigastato{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:8px;font-size:calc(12px + var(--piu,0px));color:var(--muto)}
 .rigastato b{font-weight:700;color:var(--testo)}
 .targa{border:1px solid currentColor;border-radius:20px;padding:1px 8px;font-size:calc(10px + var(--piu,0px));font-weight:800;white-space:nowrap;opacity:.8}
 .nota{font-size:calc(11px + var(--piu,0px));color:var(--muto);line-height:1.35}
 .misurini{display:grid;grid-template-columns:repeat(auto-fit,minmax(calc(70px + var(--piu,0px)*5),1fr));gap:6px}
 .misurini div{background:var(--pallino);border-radius:10px;padding:6px 8px}
 .misurini b{display:block;font-size:calc(13px + var(--piu,0px));font-variant-numeric:tabular-nums;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
 .misurini span{display:block;font-size:calc(9px + var(--piu,0px));letter-spacing:0;text-transform:uppercase;color:var(--muto);overflow:hidden;text-overflow:ellipsis}
 .t-tessere.acceso .rigastato,.t-tessere.acceso .rigastato b,.t-tessere.acceso .nota{color:#3a3005}
 .t-tessere.acceso .misurini div{background:#ffffff8c;color:#17150e} .t-tessere.acceso .misurini span{color:#5a4b0c}
 .c.caldaia,.c.caldaia.acceso{background:color-mix(in srgb,#808894 30%,var(--card));border-color:#808894;color:var(--testo)}
 .c.caldaia.acceso .rigastato,.c.caldaia.acceso .rigastato b,.c.caldaia.acceso .nota,.c.caldaia.acceso .stato,.c.caldaia.acceso .maniglia,.c.caldaia.acceso .imposta,.c.caldaia.acceso .piede .eta,.c.caldaia.acceso .piede .nota{color:var(--testo)}
 .c.caldaia.acceso .misurini div{background:var(--pallino);color:var(--testo)} .c.caldaia.acceso .misurini span{color:var(--muto)}
 .presa.di-caldaia:not(.on),.riga.multi .di-caldaia:not(.on){outline:2px dashed #808894;outline-offset:2px}
.presa.di-allarme,.leva-d.di-allarme,.tondo.di-allarme{filter:grayscale(1);opacity:.45;outline:2px dashed #808894;outline-offset:2px;cursor:help}
 /* pulsanti multipli: grandi e distanziati, per non sbagliare col dito */
 .prese,.t-tessere .prese{display:grid;grid-template-columns:repeat(auto-fill,minmax(64px,1fr));gap:12px;margin-top:0} .t-tessere .prese{margin-top:12px}
 .presa,.t-tessere .presa{min-width:0;min-height:56px;padding:8px 2px;border-radius:14px;font-size:calc(17px + var(--piu,0px));white-space:nowrap;touch-action:manipulation}
 .c .prese.con-nomi{grid-template-columns:1fr;gap:8px} .c .prese.con-nomi .presa{min-height:46px;padding:8px 10px;font-size:calc(14px + var(--piu,0px));white-space:normal;overflow-wrap:anywhere;line-height:1.25}
 .misurini .largo{grid-column:1/-1}
 .misurini div:nth-child(odd):has(+ .largo){grid-column:1/-1}
.misurini.pinze-s{grid-template-columns:1fr 1fr}
.misurini.pinze-s div:last-child:nth-child(odd){grid-column:1/-1}
 .t-righe .misurini{order:4;flex:1 0 100%;grid-template-columns:repeat(auto-fit,minmax(92px,1fr))}
 .t-righe .misurini .largo{grid-column:1/-1}
 .stato-d{display:inline-flex;align-items:center;gap:6px;border-radius:20px;padding:3px 10px;font-weight:800;font-size:calc(11px + var(--piu,0px));text-transform:uppercase;white-space:nowrap;color:#fff}
 .stato-d::before{content:"";width:7px;height:7px;border-radius:4px;background:currentColor}
 .segnale{display:inline-flex;align-items:flex-end;gap:2px;font-weight:800;white-space:nowrap}
 .segnale i{width:3px;background:currentColor;opacity:.25;border-radius:1px}
 .segnale i:nth-child(1){height:4px} .segnale i:nth-child(2){height:7px} .segnale i:nth-child(3){height:10px} .segnale i:nth-child(4){height:13px;margin-right:4px}
 .segnale i.on{opacity:1} .segnale.debole{color:var(--rosso)}
 .stato-d.si{background:#08773f} .stato-d.no{background:#5f6673} .stato-d.ko{background:#c02c48} .stato-d.allerta{background:#9a5b00} .stato-d.moto{background:#e07400}
 .gira{display:inline-block;width:13px;height:13px;margin-right:8px;vertical-align:-2px;border:2px solid currentColor;border-right-color:transparent;border-radius:50%;animation:gira .8s linear infinite}
 @keyframes gira{to{transform:rotate(360deg)}}
 #cerca-stato{display:flex;gap:12px;align-items:center;margin:14px 0;font-weight:800}
 .rotella{flex:none;width:34px;height:34px;border:4px solid var(--accento);border-right-color:transparent;border-radius:50%;animation:gira .9s linear infinite}
 #cerca-stato.fermo .rotella{display:none}
 #cerca-lista{display:grid;gap:8px;margin:14px 0;max-height:45vh;overflow:auto}
 .nuovo{flex-wrap:wrap;display:flex;justify-content:space-between;gap:10px;align-items:center;background:var(--pallino);border-radius:10px;padding:10px 12px;font-weight:800}
 #ver{position:fixed;right:14px;bottom:10px;color:var(--versione);font-size:calc(11px + var(--piu,0px));font-weight:700}
 #tre,#velo-menu{display:none}
 @media (max-width:720px){
  header #adesso,main:not(.guida) #titolo,main.fuori-casa:not(.guida) header{display:none}
  #app{display:block} nav{position:relative;display:flex;justify-content:space-between;align-items:center;gap:10px;border-right:0;border-bottom:1px solid var(--linea);padding:8px 14px}
  .logo{padding:0;font-size:calc(19px + var(--piu,0px))}
  nav #tre{display:block;flex:none;width:48px;height:42px;padding:0;text-align:center;font-size:22px;border:2px solid var(--accento);border-radius:10px;color:var(--accento)}
  #voci-menu{display:none;position:absolute;top:calc(100% + 4px);right:10px;width:min(270px,calc(100vw - 20px));max-height:calc(100vh - 80px);max-height:calc(100dvh - 80px);overflow:auto;z-index:41;background:var(--card);border:1px solid var(--linea);border-radius:14px;box-shadow:0 14px 40px #0008}
  nav.aperto #voci-menu{display:block} nav.aperto #velo-menu{display:block;position:fixed;inset:0;z-index:40;background:#0008}
  nav.aperto #tre{position:relative;z-index:42}
  #voci-menu button{font-size:calc(13px + var(--piu,0px)*.5);letter-spacing:.5px;padding:13px 16px;border-bottom:1px solid var(--linea)}
  #sotto[hidden]{display:none} #sotto button{padding-left:34px}
  #adesso{flex-basis:100%;order:0}
  header .azioni{display:grid;grid-template-columns:1fr 1fr;width:100%} header .azioni .btn{padding:11px 6px}
  main{padding:14px 14px 10px}
  #ver{position:static;text-align:right;padding:0 14px 12px}
 }
 .temi{display:grid;gap:14px;grid-template-columns:repeat(auto-fill,minmax(220px,1fr))}
 .tema{border:2px solid var(--bordo-card);border-radius:12px;background:var(--card);color:var(--testo);padding:14px;cursor:pointer;font-family:inherit;font-weight:800;text-transform:uppercase;text-align:left}
 .tema.att{border-color:var(--accento)}
#salvaschermo{margin-bottom:18px} #salvaschermo>.riquadro>h3{margin-top:0}
 .ripristina-t{margin-top:22px} .sv-sensori{display:grid;gap:8px;max-width:760px} .sv-come{margin-bottom:8px} .sv-sensore{display:grid;grid-template-columns:40px minmax(0,1fr) minmax(0,1fr);gap:4px 10px;align-items:center} .sv-sensore>:last-child input{width:100%;box-sizing:border-box} @media (max-width:560px){.sv-sensore{grid-template-columns:40px minmax(0,1fr)} .sv-sensore>:last-child{grid-column:2}} .sv-sensore .scelta-d small{display:block;font-weight:600;color:var(--muto2)} #salvaschermo .btn.giallo{margin-bottom:14px} .scheda-hdmi>.btn{margin-top:12px} .ordine-schermo{margin-top:8px}
 .anteprima.sv{background:#000;flex-direction:column;align-items:center;justify-content:center;gap:4px;color:#c3c9d2;font-weight:800;font-variant-numeric:tabular-nums}
 .anteprima.sv span+span{font-size:12px;color:#8e949d}
 .anteprima.sv-termostati{background:#070a12} .anteprima.sv-termostati span+span{border-top:2px solid #e07a1c;padding:3px 8px 0;color:#ffd9b5}
 .sv-stanze{display:grid;gap:8px;max-width:980px} .sv-stanza{display:grid;grid-template-columns:40px minmax(150px,220px) minmax(0,1fr);gap:8px 14px;align-items:center;padding:8px;border:1px solid var(--linea);border-radius:12px;background:var(--card)}
 .sv-scelte{display:flex;flex-wrap:wrap;gap:10px;align-items:center} .sv-scelte select{width:auto;max-width:100%;margin:0} .sv-scelte .seg{flex-wrap:wrap}
 .sv-gradi{display:flex;align-items:center;gap:8px} .sv-gradi b{min-width:58px;text-align:center;font-size:20px;font-variant-numeric:tabular-nums} .sv-gradi .btn{margin:0;min-width:44px}
 @media(max-width:700px){.sv-stanza{grid-template-columns:40px minmax(0,1fr)} .sv-scelte{grid-column:1/-1}}
 .anteprima.sv-foto{background:radial-gradient(circle at 74% 30%,#ffe9a0 0 9px,transparent 10px),linear-gradient(160deg,transparent 56%,#2f7a4a 57%),linear-gradient(200deg,transparent 62%,#3b8f58 63%),linear-gradient(#5aa7e0,#bfe2f7)}
 .foto-griglia{display:grid;grid-template-columns:repeat(auto-fill,minmax(130px,1fr));gap:10px;margin:10px 0}
 .foto-una{position:relative;aspect-ratio:16/10;border-radius:9px;overflow:hidden;background:#000;border:1px solid var(--linea)}
 .foto-una img{width:100%;height:100%;object-fit:cover} .foto-una .btn{position:absolute;top:5px;right:5px;padding:4px 10px;min-height:0}
 .anteprima{height:90px;border-radius:8px;margin-bottom:12px;padding:14px;display:flex;gap:10px;border:1px solid var(--linea)}
 .anteprima i{flex:1;border-radius:6px;border:1px solid}
 .anteprima.f-tessere i,.anteprima.f-righe i,.anteprima.f-pannelli i{background:var(--tess);border-color:var(--bordo-card)}
 .anteprima.f-tessere i{border-radius:14px} .anteprima.f-tessere i:nth-child(2){background:#f6c21c}
 .anteprima.f-righe{flex-direction:column;gap:5px;padding:9px} .anteprima.f-righe i{border-left:5px solid #f0b90d}
 .anteprima.f-pannelli i{border-top:14px solid var(--pallino)}
</style></head><body>
<div id="app">
<nav><div class="logo" data-nome="__NOME__">__LOGO__</div></nav>
<main>
 <header><div><h1 id="titolo">Controllo casa</h1><div class="muto" id="conta"></div></div>
  <div id="adesso" hidden><b></b><span></span></div>
  <div class="azioni"><button class="btn giallo" id="add">+ Aggiungi Zigbee</button><button class="btn giallo" id="addshelly">+ Aggiungi Shelly</button><button class="btn giallo" id="addwifi">+ Aggiungi Wi-Fi</button><button class="btn" id="stop" hidden>Annulla</button><button class="btn" id="sync">Sincronizza</button><button class="btn" id="scan">Scansiona</button><button class="btn" id="segnale">Segnale</button></div></header>
 <div id="avvisi"><div id="pair"></div><div id="msg"></div></div>
 <div id="vista"></div>
</main></div>
<dialog id="scelta"><h3>Aggiungi <span class="giallo">dispositivo Zigbee</span></h3>
 <div class="muto">Dove vuoi collegarlo? Dopo la scelta hai 2 minuti per mettere il dispositivo in pairing.</div>
 <div id="elenco"></div><button class="btn" id="chiudi">Chiudi</button></dialog>
<dialog id="cerca" aria-labelledby="cerca-titolo"><h3 id="cerca-titolo">Cerco <span class="giallo">dispositivi Zigbee</span></h3>
 <div id="cerca-stato" role="status"><i class="rotella"></i><span></span></div>
 <div class="muto">Metti il dispositivo in pairing (di solito tieni premuto il tasto finché la spia lampeggia).</div>
 <div id="cerca-lista"></div>
 <div class="azioni"><button class="btn" id="cerca-fine">Ferma la ricerca</button></div></dialog>
<dialog id="shelly"><h3>Aggiungi <span class="giallo">dispositivo Shelly</span></h3>
 <div id="shelly-stato" role="status"><i class="rotella"></i><span></span></div>
 <div id="shelly-lista" class="associa-lista"></div><div id="shelly-modulo"></div>
 <div class="azioni"><button class="btn" id="shelly-ancora">Cerca di nuovo</button><button class="btn" id="shelly-fine">Chiudi</button></div></dialog>
<dialog id="wifi"><h3>Aggiungi <span class="giallo">dispositivo Wi-Fi</span></h3>
 <ol><li>Collega il telefono alla rete Wi-Fi di casa a 2,4 GHz.</li><li>Premi <b>Sono pronto</b> qui sotto.</li>
 <li>Sul dispositivo tieni premuto il pulsante (di solito 5 secondi) finché la spia lampeggia.</li>
 <li>Nell'app Tuya Smart o Smart Life tocca <b>+</b>, poi Aggiungi dispositivo, e segui l'app.</li></ol>
 <div class="muto">Il pannello aspetta 5 minuti e mostra il dispositivo appena compare.</div>
 <div class="azioni"><button class="btn" id="wifi-no">Chiudi</button><button class="btn giallo" id="wifi-si">Sono pronto</button></div></dialog>
<dialog id="disp"><h3></h3><div id="disp-corpo"></div><div class="azioni"><button class="btn" id="disp-chiudi">Chiudi</button></div></dialog>
<dialog id="menu"><h3></h3><div class="muto"></div><div id="voci"></div></dialog>
<dialog id="avviso" aria-labelledby="avviso-titolo"><h3 id="avviso-titolo"><span></span></h3><p></p><input type="text" aria-label="Valore">
 <div class="azioni"><button class="btn" id="no">Annulla</button><button class="btn" id="si">OK</button></div></dialog>
<div id="ver">versione __VERSIONE__</div>
<script>
const $ = s => document.querySelector(s);
const TOCCO = document.documentElement.hasAttribute("data-tocco");     // il monitor della Raspberry
function el(tag, testo, classe){const e=document.createElement(tag);if(testo)e.textContent=testo;if(classe)e.className=classe;return e}
const tratto = (d, w, extra) => '<path d="'+d+'" fill="none" stroke="currentColor" stroke-width="'+(w||4)+'" stroke-linecap="round" stroke-linejoin="round" '+(extra||"")+'/>';
const anta = d => '<path d="'+d+'" fill="#f8c51c" fill-opacity=".3" stroke="#f8c51c" stroke-width="3" stroke-linejoin="round"/>';
const giallo = (d, w) => '<path d="'+d+'" fill="none" stroke="#f8c51c" stroke-width="'+(w||4)+'" stroke-linecap="round" stroke-linejoin="round"/>';
const punto_ = (x, y, col) => '<circle cx="'+x+'" cy="'+y+'" r="3" fill="'+(col||"currentColor")+'"/>';
const TELAIO = tratto("M4 4H60V60H4Z");
const VANO = tratto("M12 60V6H52V60")+tratto("M4 60H60",3);
const LUCCHETTO = [tratto("M20 30V20a12 12 0 0 1 24 0V30",5)+'<rect x="13" y="30" width="38" height="28" rx="5" fill="currentColor"/>',
  giallo("M20 30V16a12 12 0 0 1 24 0v3",5)+anta("M13 30H51V58H13Z")];
const PILASTRI = tratto("M6 60V12M58 60V12",6)+tratto("M2 60H62",3);
// per ogni tipo: quattro disegni, ciascuno [chiuso, aperto]
const ICONE = {
  porta: [
    [VANO+tratto("M18 12H46V60H18Z",3)+punto_(40,37), VANO+anta("M14 8L37 15V54L14 60Z")+punto_(32,36,"#f8c51c")],
    [VANO+tratto("M18 12H46V60H18ZM23 18H41V30H23ZM23 38H41V54H23Z",3), VANO+anta("M14 8L37 15V54L14 60Z")+giallo("M19 17L32 20V30L19 29ZM19 37L32 38V50L19 52Z",2)],
    [VANO+tratto("M18 12H46V60H18ZM22 17H42V44H22ZM32 17V44M22 30H42",3)+punto_(40,51), VANO+anta("M14 8L37 15V54L14 60Z")+giallo("M19 16L32 20V41L19 42Z",2)],
    LUCCHETTO],
  finestra: [
    [TELAIO+tratto("M32 6V58M6 32H58",3), TELAIO+anta("M8 8L27 15V49L8 56ZM56 8L37 15V49L56 56Z")],
    [tratto("M8 10H56V54H8ZM32 10V54",3)+tratto("M4 6H60",5)+tratto("M10 8Q22 26 10 52M54 8Q42 26 54 52",3), tratto("M8 10H56V54H8Z",3)+giallo("M4 6H60",5)+anta("M10 8Q16 30 10 52ZM54 8Q48 30 54 52Z")],
    [tratto("M10 58V30a22 22 0 0 1 44 0V58ZM32 8V58M10 34H54",3.5), tratto("M10 58V30a22 22 0 0 1 44 0V58Z",3.5)+anta("M12 31Q14 14 26 12V52L12 56ZM52 31Q50 14 38 12V52L52 56Z")],
    LUCCHETTO],
  cancello: [
    [PILASTRI+tratto("M12 20H52M12 50H52M18 16V55M25 16V55M32 16V55M39 16V55M46 16V55",3), PILASTRI+giallo("M11 18L22 24V50L11 56M17 21V53M53 18L42 24V50L53 56M47 21V53",3)],
    [tratto("M4 56H60",3)+tratto("M8 16H56V46H8ZM17 16V46M26 16V46M35 16V46M44 16V46",3)+punto_(16,52)+punto_(48,52), tratto("M4 56H60M6 56V14",3)+giallo("M34 16H60V46H34ZM43 16V46M52 16V46",3)+punto_(40,52,"#f8c51c")+punto_(55,52,"#f8c51c")+giallo("M28 31H12M18 25L12 31L18 37",3)],
    [PILASTRI+tratto("M11 26Q32 4 53 26M11 50H53M32 15V56M20 19V56M44 19V56",3), PILASTRI+giallo("M11 26Q16 18 24 16V54L11 58M17 20V56M53 26Q48 18 40 16V54L53 58M47 20V56",3)],
    [tratto("M12 60V30",7)+tratto("M4 60H60",3)+tratto("M12 32H60",6)+tratto("M26 29V35M40 29V35M54 29V35",2,'opacity=".4"'), tratto("M12 60V30",7)+tratto("M4 60H60",3)+giallo("M13 31L46 4",6)+punto_(12,32,"#f8c51c")]],
  basculante: [
    [tratto("M6 60V14L32 4L58 14V60")+tratto("M13 22H51M13 31H51M13 40H51M13 49H51M13 58H51",3), tratto("M6 60V14L32 4L58 14V60")+anta("M13 20H51V30H13Z")+giallo("M32 54V38M25 45L32 38L39 45",4)],
    [tratto("M6 60V12H58V60")+tratto("M13 19H51V60H13ZM26 40H38",3), tratto("M6 60V12H58V60")+anta("M13 19H51L58 34H6Z")],
    [tratto("M6 60V14L32 4L58 14V60")+tratto("M13 20H51V58H13ZM13 33H51M13 46H51",3), tratto("M6 60V14L32 4L58 14V60")+giallo("M13 22H51",5)+'<path d="M16 52V44L22 35H42L48 44V52Z" fill="currentColor"/>'+punto_(21,56)+punto_(43,56)],
    LUCCHETTO]
};
const NOMI_APERTURA = {porta:["Porta","Porte"], finestra:["Finestra","Finestre"], cancello:["Cancello","Cancelli"], basculante:["Basculante","Basculanti e serrande"]};
function disegnoApertura(tipo, n, aperto, lato){
  return '<svg width="'+lato+'" height="'+lato+'" viewBox="0 0 64 64" aria-hidden="true">'+ICONE[tipo][n-1][aperto?1:0]+'</svg>';
}
const disegnino = dentro => '<svg width="28" height="28" viewBox="0 0 64 64" aria-hidden="true">'+dentro+'</svg>';
const TERMOMETRO = disegnino(tratto("M24 38V12a8 8 0 0 1 16 0v26a14 14 0 1 1-16 0Z",5)+'<circle cx="32" cy="49" r="7" fill="currentColor"/>'+tratto("M32 45V24",5));
const SENSORE = disegnino('<circle cx="32" cy="32" r="7" fill="currentColor"/>'+tratto("M20 44a17 17 0 0 1 0-24M44 20a17 17 0 0 1 0 24M11 53a30 30 0 0 1 0-42M53 11a30 30 0 0 1 0 42",5));
const PAGINE = {casa:["Dashboard","Dashboard"],sensori:["Sensori","Sensori"],luci:["Luci","Luci"],prese:["Prese","Prese"],fancoil:["Fancoil","Fancoil"],valvole:["Valvole","Valvole"],energia:["Energia","Energia"],scenari:["Scenari","Scenari"],automazioni:["Automazioni","Automazioni"],termostato:["Termostato","Termostato"],allarme:["Allarme","Sistema di allarme"],gateway:["Gateway","Gateway"],impostazioni:["Generali","Impostazioni generali"],rete:["Rete","Rete"],vpn:["VPN","VPN · accesso da fuori casa"],dataora:["Data e ora","Data e ora"],notifiche:["Notifiche","Notifiche"],aspetto:["Aspetto e screensaver","Aspetto"],schermo:["Uscita video","Uscita video"],audio:["Audio","Audio"],sistema:["Sistema","Stato del sistema"],registro:["Registro","Registro degli eventi"],manutenzione:["Manutenzione","Manutenzione"]};
//__CLICK__
let pagina = "casa", dati = null;

const IMPOSTA = ["impostazioni","rete","vpn","dataora","notifiche","aspetto","schermo","audio","sistema","registro","manutenzione"];   // le voci del sottomenu
let sottoAperto = false;
function menuAttivo(){
  $("main").classList.toggle("guida", pagina==="wizard");
  $("main").classList.toggle("fuori-casa", pagina!=="casa");     // i tasti dei dispositivi stanno solo in Dashboard
  $("main").classList.toggle("dataora", pagina==="dataora");      // li c'e gia l'orologio grande
  $("main").classList.toggle("sistema", IMPOSTA.includes(pagina));    // qui i tasti dei dispositivi non servono
  const qui = pagina==="wizard" ? "impostazioni" : pagina;
  for(const b of document.querySelectorAll("nav button[data-p]")) b.classList.toggle("att", b.dataset.p===qui);
  const padre = $("#gruppo"), sotto = $("#sotto"); if(!padre) return;
  const dentro = IMPOSTA.includes(qui);
  padre.classList.toggle("att", dentro); padre.setAttribute("aria-expanded", sottoAperto);
  padre.lastChild.textContent = sottoAperto ? "▴" : "▾";
  sotto.hidden = !sottoAperto;
}
function voceMenu(chiave){
  const b = el("button",PAGINE[chiave][0]); b.dataset.p = chiave;
  b.onclick = async () => {
    tendina(false); pagina = chiave; sottoAperto = IMPOSTA.includes(chiave); $("#vista").replaceChildren(); disegna();
    if((chiave==="scenari" || chiave==="automazioni") && !scenari){
      await caricaScenari();
      if(pagina==="automazioni"){$("#vista").replaceChildren(); disegna()}
    }
  };
  return b;
}
// sul telefono le voci stanno in una tendina; sul computer #voci e il solito menu a sinistra
const voci = el("div"), tre = el("button","☰"), velo = el("div"); voci.id = "voci-menu"; tre.id = "tre"; velo.id = "velo-menu";
tre.type = "button"; tre.setAttribute("aria-label","Menu");
function tendina(aperta){
  $("nav").classList.toggle("aperto",aperta); tre.textContent = aperta ? "✕" : "☰"; tre.setAttribute("aria-expanded",aperta);
}
tre.onclick = () => tendina(!$("nav").classList.contains("aperto"));
velo.onclick = () => tendina(false);
document.addEventListener("keydown", e=>{if(e.key==="Escape") tendina(false)});
tendina(false); $("nav").append(tre, velo, voci);
for(const chiave of Object.keys(PAGINE)){
  if(chiave!=="impostazioni" && IMPOSTA.includes(chiave)) continue;
  if(chiave!=="impostazioni"){
    voci.append(voceMenu(chiave));
    if(chiave==="gateway"){        // la pagina di Zigbee2MQTT sta sullo stesso sistema, porta 8080
      const z = el("button","Zigbee2MQTT ↗"); z.dataset.voce = "z2m"; z.title = "Apre Zigbee2MQTT in un'altra scheda";
      z.onclick = () => tendina(false) || window.open("http://"+location.hostname+":8080/", "_blank", "noopener");
      voci.append(z);
    }
    continue;
  }
  const padre = el("button","Impostazioni "), sotto = el("div");
  padre.id = "gruppo"; padre.append(el("span","▾")); sotto.id = "sotto"; sotto.hidden = true;
  padre.onclick = () => {sottoAperto = !sottoAperto; menuAttivo()};     // apre solo il sottomenu
  for(const c of IMPOSTA) sotto.append(voceMenu(c));
  voci.append(padre, sotto);
}
// ---- menu: l'ordine vale ovunque, le voci nascoste solo su telefono e tablet (schermo a tocco)
const tocco = matchMedia("(pointer: coarse)");
const letta = voce => (document.documentElement.dataset[voce]||"").split(" ").filter(Boolean);
const nascoste = () => letta("nascoste");
const MENU_PAGINE = Object.keys(PAGINE).filter(c=>!IMPOSTA.includes(c)).flatMap(c=>c==="gateway" ? [c,"z2m"] : [c]);
const MENU_GRUPPI = [["Pagine",MENU_PAGINE],["Dentro Impostazioni",IMPOSTA]];
const TUTTE_LE_VOCI = MENU_GRUPPI.flatMap(g=>g[1]).filter(v=>v!=="aspetto");     // quelle che si possono nascondere
const MENU_PRONTI = [["Tutto",TUTTE_LE_VOCI],["Famiglia",["casa","luci","prese","fancoil","valvole","termostato","allarme"]],["Essenziale",["luci","termostato"]]];
function inOrdine(chiavi){       // l'ordine scelto; una voce nuova va subito dopo quella che la precede di partenza
  const esito = letta("ordine").filter(v=>chiavi.includes(v));
  if(!esito.length) return [...chiavi];
  chiavi.forEach((v,i)=>{ if(!esito.includes(v)) esito.splice(i ? esito.indexOf(chiavi[i-1])+1 : 0, 0, v) });
  return esito;
}
function applicaMenu(){
  const via = tocco.matches ? nascoste() : [];
  for(const [contenitore,chiavi,prima] of [[voci,MENU_PAGINE,$("#gruppo")],[$("#sotto"),IMPOSTA,null]]){
    const bottoni = inOrdine(chiavi).map(c=>contenitore.querySelector('button[data-p="'+c+'"], button[data-voce="'+c+'"]')).filter(Boolean);
    const ora = [...contenitore.children].filter(x=>bottoni.includes(x));
    if(bottoni.some((b,i)=>ora[i]!==b)) for(const b of bottoni) contenitore.insertBefore(b, prima);
    for(const b of bottoni) b.hidden = via.includes(b.dataset.p || b.dataset.voce);
  }
}
let menuInSalvataggio = 0, menuTrascino = false;
async function mandaMenu(modifica){
  applicaMenu(); disegna(); menuInSalvataggio++;
  try{
    const r = await invia("/api/menu",modifica);
    if(!r.ok) avvisa("Non salvato","La modifica del menu non è stata salvata.");
  }catch(e){avvisa("Non salvato","Sistema non raggiungibile.")}
  menuInSalvataggio--;
}
function salvaMenu(lista){document.documentElement.dataset.nascoste = lista.join(" "); return mandaMenu({nascoste:lista})}
function salvaOrdineMenu(lista){document.documentElement.dataset.ordine = lista.join(" "); return mandaMenu({ordine:lista})}
const ordineInPagina = () => [...document.querySelectorAll("#voci-scelta .riga-menu")].map(x=>x.dataset.voce_);
// trascinamento con le tre lineette: si spostano le vicine, cosi la riga presa non lascia mai la pagina
function trascinaVoce(riga, presa, leggi=ordineInPagina, salva=salvaOrdineMenu){
  presa.onpointerdown = e => {
    if(e.button) return;
    e.preventDefault(); menuTrascino = true; riga.classList.add("presa");
    const prima = leggi().join(" ");
    let y = e.clientY;
    const sistema = () => {
      let v;
      while((v = riga.previousElementSibling) && y < v.getBoundingClientRect().top + v.offsetHeight/2) riga.after(v);
      while((v = riga.nextElementSibling) && y > v.getBoundingClientRect().top + v.offsetHeight/2) riga.before(v);
    };
    const muovi = ev => {y = ev.clientY; sistema()};
    const scorri = setInterval(()=>{       // vicino ai bordi la pagina scorre da sola
      const passo = y < 90 ? -10 : y > innerHeight-90 ? 10 : 0;
      if(passo){window.scrollBy({top:passo, behavior:"instant"}); sistema()}
    }, 30);
    const fine = () => {
      clearInterval(scorri); menuTrascino = false; riga.classList.remove("presa");
      removeEventListener("pointermove",muovi); removeEventListener("pointerup",fine); removeEventListener("pointercancel",fine);
      if(leggi().join(" ")!==prima) salva(leggi());
    };
    addEventListener("pointermove",muovi); addEventListener("pointerup",fine); addEventListener("pointercancel",fine);
  };
  presa.onkeydown = e => {       // da tastiera: frecce su e giu
    const v = e.key==="ArrowUp" ? riga.previousElementSibling : e.key==="ArrowDown" ? riga.nextElementSibling : null;
    if(!v) return;
    e.preventDefault();
    if(e.key==="ArrowUp") riga.after(v); else riga.before(v);
    const chiave = riga.dataset.voce_;
    salva(leggi());
    (presa.isConnected ? presa : document.querySelector('#voci-scelta .riga-menu[data-voce_="'+chiave+'"] .presa-menu'))?.focus();
  };
}
applicaMenu();
tocco.addEventListener("change", applicaMenu);
function riquadroVociMenu(){
  const radice = el("div"); radice.id = "voci-scelta";
  const h = el("h2","Voci "); h.append(el("span","del menu","giallo"));
  const r = el("div","","riquadro"), pronti = el("div","","azioni"), via = nascoste();
  r.append(el("div","Trascina le tre lineette per cambiare l'ordine: vale su tutti gli apparecchi, PC compreso. Gli interruttori nascondono le voci solo su telefono e tablet, senza spegnere niente.","muto"));
  for(const [nome,mostra] of MENU_PRONTI){
    const da = TUTTE_LE_VOCI.filter(v=>!mostra.includes(v));
    const uguale = da.length===via.length && da.every(v=>via.includes(v));
    pronti.append(bottone(nome, uguale?"giallo":"", ()=>salvaMenu(da)));
  }
  r.append(pronti);
  for(const [titolo,chiavi] of MENU_GRUPPI){
    const gruppo = el("div");
    for(const v of inOrdine(chiavi)){
      const nome = v==="z2m" ? "Zigbee2MQTT" : PAGINE[v][0], fissa = v==="aspetto", su = !via.includes(v);
      const riga = el("div","","riga-menu"+(su?" su":"")); riga.dataset.voce_ = v;
      const presa = el("button","","presa-menu"); presa.type = "button"; presa.title = "Sposta";
      presa.setAttribute("aria-label","Sposta "+nome); presa.append(el("b"));
      const b = el("button","","leva-menu"); b.type = "button"; b.append(el("span",nome));
      if(fissa) b.append(el("small","sempre visibile"));
      else{
        b.append(el("i")); b.setAttribute("role","switch"); b.setAttribute("aria-checked",su);
        b.onclick = () => salvaMenu(su ? [...nascoste(), v] : nascoste().filter(x=>x!==v));
      }
      riga.append(presa, b); gruppo.append(riga); trascinaVoce(riga, presa);
    }
    r.append(el("h4",titolo), gruppo);
  }
  if(letta("ordine").length){const t = el("div","","azioni"); t.append(bottone("Ordine di partenza","",()=>salvaOrdineMenu([]))); r.append(t)}
  radice.append(h,r);
  return radice;
}

function salvaAspetto(voce, valore){
  // il monitor non ha password: il suo stile del grafico si salva a parte, gli altri aspetti si scelgono da fuori
  if("tocco" in document.documentElement.dataset){
    if(voce==="grafico") invia("/api/schermo/grafico",{grafico:valore}).catch(()=>{});
    return;
  }
  invia("/api/aspetto",{voce:voce, valore:valore}).then(r=>{if(!r.ok) avvisa("Non salvato","La scelta vale solo fino alla ricarica della pagina.")});
}
// chi aveva gia scelto nel browser (versioni precedenti) non perde la scelta
if(!("salvato" in document.documentElement.dataset)){
  for(const voce of ["tema","schede","testo"]){
    let v; try{v = localStorage.getItem(voce)}catch(e){}
    if(v){document.documentElement.dataset[voce] = v; setTimeout(()=>salvaAspetto(voce,v))}
  }
}
let ultimoTasto = null;      // l'ultimo tasto premuto nella pagina (non quelli delle finestre di conferma)
document.addEventListener("click", e=>{const b = e.target.closest("button"); if(b && !b.closest("dialog")){ultimoTasto = b; setTimeout(()=>{if(ultimoTasto===b) ultimoTasto = null},60000)}}, true);
function occupa(b){                     // cerchietto che gira sul tasto; restituisce la funzione che lo chiude
  const prima = [...b.childNodes], spento = b.disabled, da = Date.now(), scritta = b.textContent;
  b.style.minWidth = b.offsetWidth+"px"; b.disabled = true; b.classList.add("inviando");
  b.replaceChildren(el("span","","gira"), scritta);
  return async ok => {
    await new Promise(f=>setTimeout(f, Math.max(0, 700-(Date.now()-da))));     // abbastanza da vederlo
    b.replaceChildren(ok?"✓ Fatto":"Non riuscito");
    setTimeout(()=>{b.replaceChildren(...prima); b.disabled = spento; b.classList.remove("inviando"); b.style.minWidth = ""},1500);
  };
}
async function invia(url, corpo){
  const b = ultimoTasto; ultimoTasto = null;
  // Sincronizza, Scansiona, Segnale e aggiornamento hanno gia il loro cerchietto
  const fine = b && b.isConnected && b.matches(".btn") && !b.matches("#sync,#scan,#segnale,.frecce button,.freccia") && !b.querySelector(".gira") ? occupa(b) : null;
  try{
    const r = await fetch(url,{method:"POST",headers:{"Content-Type":"application/json","X-Casa":"1"},body:corpo&&JSON.stringify(corpo)});
    if(fine) await fine(r.ok);
    return r;
  }catch(e){if(fine) await fine(false); throw e}
}

// Finestre di avviso nello stile del pannello (al posto di quelle del browser).
// Restituisce true/false, oppure il testo scritto (null se annullato) quando c'e il campo.
function finestrella({titolo, testo, valore, ok="OK", annulla="Annulla", pericolo=false, extra=null}){
  const d = $("#avviso"), campoTesto = d.querySelector("input"), si = $("#si"), no = $("#no");
  const conCampo = valore !== undefined;
  d.querySelector("h3 span").textContent = titolo;
  d.querySelector("p").textContent = testo;
  if(extra) d.querySelector("p").after(extra);
  campoTesto.hidden = !conCampo; campoTesto.value = conCampo ? valore : "";
  si.textContent = ok; si.className = "btn "+(pericolo?"rosso":"giallo");
  no.textContent = annulla || ""; no.hidden = !annulla;
  d.classList.toggle("pericolo", pericolo);
  d.returnValue = "";
  si.onclick = () => d.close("si");
  no.onclick = () => d.close("no");
  campoTesto.onkeydown = e => {if(e.key==="Enter"){e.preventDefault(); d.close("si")}};
  d.showModal();
  if(conCampo) campoTesto.focus(); else (pericolo ? no : si).focus();
  return new Promise(fine => d.addEventListener("close", () => {
    const confermato = d.returnValue==="si";
    if(extra) extra.remove();
    fine(conCampo ? (confermato ? campoTesto.value : null) : confermato);
  }, {once:true}));
}
const avvisa = (titolo, testo) => finestrella({titolo:titolo, testo:testo, annulla:null});


// ------- ordine delle schede ed eliminazione (menu con le tre lineette)
let trascinato = null;
function sposta(id, gruppo, dove){
  const sezioneIds = gruppo.filter(x=>x!==id);
  sezioneIds.splice(Math.max(0, Math.min(dove, sezioneIds.length)), 0, id);
  const ids = dati.dispositivi.map(d=>d.id);
  // gli id della sezione si ridistribuiscono nei posti che gia occupavano
  let n = 0;
  const nuovi = ids.map(x => gruppo.includes(x) ? sezioneIds[n++] : x);
  const perId = new Map(dati.dispositivi.map(d=>[d.id,d]));
  dati.dispositivi = nuovi.map(x=>perId.get(x));
  disegna();
  invia("/api/ordine",{ids:nuovi});
  return sezioneIds;
}
async function eliminaDispositivo(d){
  const collegati = d.tipo==="Gateway" ? " ATTENZIONE: è un gateway, anche i dispositivi Zigbee collegati smetteranno di funzionare." : "";
  if(!await finestrella({titolo:"Elimina dispositivo", pericolo:true, ok:"Elimina",
      testo: d.z2m ? "Rimuovere "+d.nome+" dalla chiavetta Zigbee? Per riaverlo va associato di nuovo." : "Eliminare "+d.nome+" dal tuo account Tuya? Sparisce anche dall'app sul telefono e per riaverlo va associato di nuovo."+collegati})) return;
  const r = await invia("/api/dispositivo/elimina",{id:d.id});
  const j = await r.json().catch(()=>({}));
  avvisa(r.ok?"Eliminato":"Non eliminato", j.messaggio || j.detail || "Errore");
}
function apriMenu(d, gruppo, mossa = sposta){
  const m = $("#menu");
  m.querySelector("h3").textContent = d.nome;
  const posto = gruppo.indexOf(d.id);
  m.querySelector(".muto").textContent = "Posizione "+(posto+1)+" di "+gruppo.length;
  const voce = (testo, classe, spenta, azione) => {const b = bottone(testo,classe,azione); b.disabled = spenta; return b};
  const muovi = dove => apriMenu(d, mossa(d.id, gruppo, dove), mossa);
  $("#voci").replaceChildren(
    voce("◀ Sposta prima","",posto===0,()=>muovi(posto-1)),
    voce("Sposta dopo ▶","",posto===gruppo.length-1,()=>muovi(posto+1)),
    voce("Metti per primo","",posto===0,()=>muovi(0)),
    voce("Tutti i dati","",false,()=>{
      const ora = dati.dispositivi.find(x=>x.id===d.id) || d, box = el("div","","dati");
      if(!ora.dati.length) box.textContent = "Nessun dato ricevuto.";
      if(ora.indirizzo) box.prepend(el("div","Indirizzo Zigbee: "+ora.indirizzo,"indirizzo"));
      for(const x of ora.dati) box.append(el("div",x.dp+" · "+x.codice+" = "+x.valore));
      $("#voci").querySelector(".dati")?.remove(); $("#voci").append(box);
    }),
    voce("Sposta in stanza"+(stanzaDi(d.id)?" (ora: "+stanzaDi(d.id).nome+")":""),"",false,()=>{
      const box = el("div","","dati"), prima = stanzaDi(d.id);
      const scegli = (id, nome) => bottone(nome, (prima?prima.id:"")===id?"giallo":"", async()=>{
        if(await chiedi("/api/stanze/sposta",{dispositivo:d.id, stanza:id},"Stanza")){m.close(); await aggiorna()}
      });
      box.append(...dati.stanze.stanze.map(s=>scegli(s.id,s.nome)), scegli("","Nessuna stanza"));
      if(!dati.stanze.stanze.length) box.prepend(el("div","Crea prima una stanza dalla pagina Sensori."));
      $("#voci").querySelector(".dati")?.remove(); $("#voci").append(box);
    }),
    ...(d.interruttori.length || d.testina ? [voce("Che cos'è?"+(d.genere?" (ora: "+GENERI[d.genere].uno+")":""),"",false,()=>{
      const box = el("div","","dati");
      for(const [v,nome] of [...(d.interruttori.length ? [["luce","Luce"],["presa","Presa"],["fancoil","Fancoil"]] : []),["valvola","Valvola"],["","Altro"]]) box.append(bottone(nome, (d.genere||"")===v?"giallo":"", async()=>{
        if(await chiedi("/api/genere",{ids:[d.id], genere:v},"Dispositivo")){m.close(); await aggiorna()}
      }));
      $("#voci").querySelector(".dati")?.remove(); $("#voci").append(box);
    })] : []),
    ...(d.interruttori.length>1 ? [voce("Nomi dei tasti","",false,()=>{m.close(); rinominaTasti(d)})] : []),
    ...((d.z2m && d.tipo!=="Gateway") || d.shelly ? [voce("Rinomina","",false,()=>{m.close(); rinomina(d.id, d.nome)})] : []),
    voce(d.shelly ? "Rimuovi da Raptor Hub" : d.z2m ? "Rimuovi dalla chiavetta" : "Elimina dall'account Tuya","rosso",false,()=>{m.close(); eliminaDispositivo(d)}),
    voce("Chiudi","giallo",false,()=>m.close()));
  if(!m.open) m.showModal();
}
async function rinominaTasti(d){
  const m = el("div","","modulo");
  const campi = d.interruttori.map(i=>{
    const c = el("input"); c.maxLength = 20; c.value = i.etichetta; c.dataset.dp = i.dp;
    c.placeholder = nomePresa({nome:i.nome});
    m.append(campo(nomePresa({nome:i.nome}),c)); return c;
  });
  if(!await finestrella({titolo:"Nomi dei tasti", ok:"Salva", extra:m, testo:d.nome+": scrivi il nome di ogni tasto. Vuoto = resta il numero."})) return;
  const nomi = {}; for(const c of campi) nomi[c.dataset.dp] = c.value;
  const x = await invia("/api/dispositivo/tasti",{id:d.id, nomi:nomi});
  if(!x.ok){avvisa("Non salvato","Riprova."); return}
  await aggiorna();
}
function maniglia(d, gruppo, bordo){
  const b = el("button","☰","maniglia");
  b.type = "button"; b.title = "Sposta o elimina"; b.setAttribute("aria-label","Menu di "+d.nome);
  b.onclick = () => apriMenu(d, gruppo);
  b.draggable = true;   // con il mouse si puo anche trascinare
  b.ondragstart = e => {trascinato = {id:d.id, gruppo:gruppo}; e.dataTransfer.setData("text/plain",d.id); e.dataTransfer.setDragImage(bordo,20,20)};
  b.ondragend = () => {trascinato = null; disegna()};
  const valido = () => trascinato && trascinato.id!==d.id && trascinato.gruppo.includes(d.id);
  bordo.ondragover = e => {if(valido()){e.preventDefault(); bordo.classList.add("sopra")}};
  bordo.ondragleave = () => bordo.classList.remove("sopra");
  bordo.ondrop = e => {
    if(!valido()) return;
    e.preventDefault();
    const t = trascinato; trascinato = null;
    sposta(t.id, t.gruppo, t.gruppo.indexOf(d.id));
  };
  return b;
}

function comandiScheda(d, gruppo, bordo){
  const menu = maniglia(d,gruppo,bordo);
  if(!d.impostabile) return menu;
  const s = el("span","","comandi-scheda"), b = el("button","⚙","maniglia imposta");
  b.type = "button"; b.title = "Impostazioni"; b.setAttribute("aria-label","Impostazioni di "+d.nome);
  b.onclick = () => apriDispositivo(d);
  s.append(b, menu); return s;
}

let giroDisp = 0;
async function rinomina(ident, attuale){
  const nome = await finestrella({titolo:"Nome del dispositivo", testo:"Per esempio: Presa studio, Porta ingresso."+(dati.dispositivi.some(d=>d.id===ident && d.indirizzo) ? " Indirizzo Zigbee: "+ident.replace("z2m-","") : ""), valore:attuale, ok:"Salva"});
  if(nome===null || !nome.trim()) return;
  const r = await invia("/api/dispositivo/nome",{id:ident, nome:nome});
  if(!r.ok){const j = await r.json().catch(()=>({})); avvisa("Nome non cambiato", typeof j.detail==="string"?j.detail:"Errore"); return}
  await aggiorna();
}
async function dettaglio(x){ const j = await x.json().catch(()=>({})); return typeof j.detail==="string" ? j.detail : "Errore" }
function apriDispositivo(d){
  const f = $("#disp"), corpo = $("#disp-corpo"), base = "/api/dispositivi/"+encodeURIComponent(d.id), giro = ++giroDisp;
  const vivo = () => giro===giroDisp && f.open;
  f.querySelector("h3").textContent = d.nome;
  const consumi = el("div"), impostazioni = el("div"), programmi = el("div");
  corpo.replaceChildren(consumi, impostazioni, programmi);
  $("#disp-chiudi").onclick = () => f.close();
  f.showModal();

  const mostraConsumi = () => {
    const ora = dati.dispositivi.find(x=>x.id===d.id);
    consumi.replaceChildren();
    if(ora && ora.misure.length) consumi.append(el("h4","Adesso"), misurini(ora));
  };
  mostraConsumi();
  const orologio = setInterval(()=>{ if(!vivo()){clearInterval(orologio); return} mostraConsumi() },3000);

  impostazioni.append(el("div","Leggo le impostazioni...","muto"));
  const rileggi = () => fetch(base+"/impostazioni").then(x=>x.json()).then(j=>{
    if(!vivo()) return;
    impostazioni.replaceChildren();
    if(j.voci.length) impostazioni.append(el("h4",j.voci.some(v=>v.dp.startsWith("x:"))?"Comandi e impostazioni":"Impostazioni"));
    if(j.avviso) impostazioni.append(el("div",j.avviso,"muto"));
    for(const v of j.voci){
      const riga = el("div","","voce modulo"), etichetta = el("label",v.nome), esito = el("small",v.aiuto);
      const segui = async () => {          // finche il sensore non conferma
        while(vivo()){
          const j2 = await (await fetch(base+"/impostazioni")).json(), ora = j2.voci.find(y=>y.dp===v.dp);
          if(!ora || !vivo()) return;
          esito.textContent = ora.aiuto; if(ora.aiuto.startsWith("✓")) return;
          await new Promise(f=>setTimeout(f,3000));
        }
      };
      const manda = async valore => {
        esito.textContent = "Salvo...";
        try{ const x = await invia(base+"/impostazioni",{dp:v.dp, valore:valore}); esito.textContent = x.ok ? (v.dp==="riposo" ? "✓ Salvato" : v.inverso ? "✓ Inviato. Ora premi il tasto del sensore una volta al secondo, per una decina di secondi" : "✓ Inviato al dispositivo") : await dettaglio(x); if(x.ok && v.dp==="cadenza") segui(); if(x.ok && v.dp.startsWith("conferma")){ const j = await x.json(); esito.textContent = "✓ Salvato"; if(v.dp==="conferma_n") await rileggi(); if(j.messaggio) await avvisa("Attenzione", j.messaggio) } }
        catch(e){esito.textContent = "Sistema non raggiungibile"}
      };
      let campo;
      if(v.tipo==="numero"){
        campo = el("input"); campo.type = "range"; campo.className = "cursore"; campo.min = v.min; campo.max = v.max; campo.step = v.passo;
        const gira = x => v.inverso ? +v.min + +v.max - x : x;
        campo.value = v.valore==null ? (+v.min + +v.max)/2 : gira(+v.valore);      // non letto: a meta, per non sembrare gia al minimo
        const quanto = el("b", v.valore==null ? " (non letto)" : " "+gira(+v.valore)+(v.unita?" "+v.unita:""));
        campo.oninput = () => { quanto.textContent = " "+campo.value+(v.unita?" "+v.unita:"") };
        campo.onchange = () => manda(gira(Number(campo.value)));
        etichetta.append(quanto);
      }else if(v.tipo==="colore"){
        campo = el("input"); campo.type = "color"; campo.className = "tinta"; campo.value = v.valore || "#ffffff";
        campo.onchange = () => manda(campo.value);
      }else if(v.tipo==="minuti"){
        campo = el("input"); campo.type = "number"; campo.min = 0; campo.max = v.massimo; campo.value = v.valore ?? 0;
        campo.onchange = () => { const n = Math.round(Number(campo.value)); if(n>=0 && n<=v.massimo) manda(n); else esito.textContent = "Da 0 a "+v.massimo+" minuti" };
      }else{
        const voci = v.tipo==="siono" ? [["1","Attivo"],["0","Spento"]] : v.opzioni;
        const attuale = v.valore===null ? "" : v.tipo==="siono" ? (v.valore?"1":"0") : String(v.valore);
        campo = scelte(attuale==="" ? [["","(non letto)"], ...voci] : voci); campo.value = attuale;
        campo.onchange = () => { if(campo.value!=="") manda(v.tipo==="siono" ? campo.value==="1" : campo.value) };
      }
      etichetta.append(campo); riga.append(etichetta, esito); impostazioni.append(riga);
    }
  }).catch(()=>{ if(vivo()) impostazioni.replaceChildren(el("div","Impostazioni non lette.","muto")) });
  rileggi();

  if(d.prese.length) programmiOrari(d, base, programmi, vivo);
}

function programmiOrari(d, base, radice, vivo){
  const elenco = el("div"), modulo = el("div"), stato = el("div","","muto");
  const nomeCodice = c => d.prese.length>1 ? nomePresa({nome:c}) : "";
  const quando = p => p.giorni.length===7 ? "Tutti i giorni" : p.giorni.length ? p.giorni.map(g=>GIORNI[g]).join(" ")
      : "Una volta" + (p.data.length===8 ? " il "+p.data.slice(6)+"/"+p.data.slice(4,6) : "");
  const cosa = a => d.prese.includes(a.codice) ? ((a.valore?"Accendi ":"Spegni ")+nomeCodice(a.codice)).trim() : a.codice+" = "+a.valore;
  async function carica(){
    elenco.replaceChildren(el("div","Leggo i programmi dall'account Tuya...","muto"));
    let x, j;
    try{ x = await fetch(base+"/timer"); if(!x.ok) throw await dettaglio(x); j = await x.json() }
    catch(e){ if(vivo()) elenco.replaceChildren(el("div",typeof e==="string"?e:"Programmi non letti.","muto")); return }
    if(!vivo()) return;
    elenco.replaceChildren();
    if(!j.programmi.length) elenco.append(el("div","Nessun programma trovato nell'account.","muto"));
    for(const p of j.programmi){
      const r = el("div","","prog"+(p.attivo?"":" fermo")), testo = el("div"), tasti = el("div","","azioni");
      testo.append(el("b",p.ora+" · "+p.azioni.map(cosa).join(", ")), el("div",quando(p)+(p.attivo?"":" · sospeso"),"muto"));
      const esegui = async (url, corpo) => {
        stato.textContent = "";
        const y = await invia(url, corpo).catch(()=>null);
        if(y && y.ok) await carica(); else stato.textContent = y ? await dettaglio(y) : "Sistema non raggiungibile";
      };
      const via = base+"/timer/"+encodeURIComponent(p.id);
      if(p.id) tasti.append(bottone(p.attivo?"Sospendi":"Riattiva","",()=>esegui(via+"/stato",{attivo:!p.attivo})),
        bottone("Elimina","rosso",async()=>{ if(await finestrella({titolo:"Elimina programma", testo:p.ora+" · "+p.azioni.map(cosa).join(", "), ok:"Elimina", pericolo:true})) esegui(via+"/elimina") }));
      else tasti.append(el("span","si modifica dall'app","muto"));
      r.append(testo, tasti); elenco.append(r);
    }
  }
  const campi = el("div","","modulo"), ora = el("input"), azione = scelte([["1","Accendi"],["0","Spegni"]]);
  ora.type = "time"; ora.value = "07:00";
  const presa = scelte(d.prese.map(c=>[c, nomeCodice(c)||"Presa"]));
  for(const [nome,campo] of [["Ora",ora],["Cosa fare",azione], ...(d.prese.length>1?[["Quale presa",presa]]:[])]){
    const l = el("label",nome); l.append(campo); campi.append(l);
  }
  const giorni = el("div","","giorni"), scelti = new Set([0,1,2,3,4,5,6]);
  GIORNI.forEach((g,n)=>{
    const b = bottone(g,"giallo",()=>{ scelti.has(n)?scelti.delete(n):scelti.add(n); b.className = "btn "+(scelti.has(n)?"giallo":""); b.setAttribute("aria-pressed",scelti.has(n)) });
    b.setAttribute("aria-pressed",true); giorni.append(b);
  });
  const aggiungi = bottone("+ Aggiungi programma","giallo",async()=>{
    if(!ora.value){stato.textContent = "Scegli l'ora"; return}
    stato.textContent = "";
    const y = await invia(base+"/timer",{ora:ora.value, giorni:[...scelti], codice:presa.value, accendi:azione.value==="1"}).catch(()=>null);
    if(y && y.ok) await carica(); else stato.textContent = y ? await dettaglio(y) : "Sistema non raggiungibile";
  });
  const tasti = el("div","","azioni"); tasti.append(aggiungi);
  modulo.append(campi, giorni, el("div","Nessun giorno scelto = una volta sola.","muto"), tasti);
  radice.append(el("h4","Programmi orari"), elenco, el("h4","Nuovo programma"), modulo, stato);
  carica();
}

const STILI = {tessere:"Tessere", righe:"Righe compatte", pannelli:"Pannelli"};
function stileScheda(){
  return document.documentElement.dataset.schede || "tessere";
}
const POWER = '<svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.6" stroke-linecap="round" aria-hidden="true"><path d="M12 3v9M6.5 7a8 8 0 1 0 11 0"/></svg>';
const VALVOLA = '<svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3 10v10l18-10v10zM12 15V6M8 6h8"/></svg>';
const RETE = '<svg width="24" height="24" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" aria-hidden="true"><path d="M4 10a12 12 0 0 1 16 0M7.5 14a7 7 0 0 1 9 0M12 18.5h.01"/></svg>';
const nomePresa = i => i.etichetta ? i.etichetta : i.nome.startsWith("switch_usb") ? i.nome.replace("switch_usb","USB ") : i.nome.replace("switch_","Presa ");
// "Corrente: 34.0 mA" -> {etichetta:"Corrente", valore:"34 mA"}
function misura(m){
  const [etichetta, ...resto] = m.split(": ");
  return {etichetta:etichetta, valore:resto.join(": ").replace(/\\.0(?=\\s|$)/,"")};
}
function misurini(d){
  const g = el("div","","misurini"+(d.shelly?" pinze-s":""));
  for(const m of d.misure){const x = misura(m), q = el("div"); q.append(el("b",x.valore), el("span",x.etichetta)); q.title = m; if(x.etichetta==="Energia") q.className = "largo"; g.append(q)}
  return g;
}
// riga "Acceso ........ Wi-Fi", uguale in tutte le schede
function barre(s){
  const testo = s.tipo==="LQI" ? "LQI "+s.valore : s.valore+" dBm";
  const e = el("span","","segnale"+(s.tacche===1?" debole":""));
  for(let i=1;i<=4;i++) e.append(el("i","",i<=s.tacche?"on":""));
  e.append(testo);
  e.title = "Segnale "+testo+", misurato "+new Date(s.ora*1000).toLocaleString("it-IT",ore12({day:"numeric",month:"numeric",hour:"2-digit",minute:"2-digit"}));
  return e;
}
function rigaStato(d){
  const r = el("div","","rigastato");
  const accesi = d.interruttori.filter(i=>i.acceso).length;
  const [scritta, classe] = !d.ok ? ["Offline","ko"]
    : d.contatto!==null ? (d.contatto ? ["Aperta","ko"] : ["Chiusa","si"])
    : d.movimento!==null ? (d.movimento ? ["Movimento","ko"] : ["Nessun movimento","si"])
    : d.vibrazione!=null ? (d.vibrazione ? ["Vibrazione","ko"] : ["Fermo","si"])
    : d.tasto ? (d.tasto.adesso ? [maiuscola(d.tasto.ultime[0].cosa.replace(/^premuto /,"")),"moto"] : ["In attesa","si"])
    : d.situazione && d.situazione.in_moto!==null ? [d.situazione.in_moto ? "In apertura…" : "In chiusura…","moto"]
    : d.situazione && d.situazione.aperta!==null ? (d.situazione.aperta ? ["Valvola aperta","si"] : ["Valvola chiusa","no"])
    : d.valvola && d.valvola.aperta!==null ? (d.valvola.aperta ? ["Valvola aperta","si"] : ["Valvola chiusa","no"])
    : d.valvola && d.valvola.gradi!==null ? ["Valvola a "+gradi(d.valvola.gradi),"no"]
    : d.genere==="valvola" && d.interruttori.length===1 ? (accesi ? ["Valvola aperta","si"] : ["Valvola chiusa","no"])
    : d.genere==="valvola" && d.interruttori.length ? (accesi ? [accesi+(accesi===1?" aperta":" aperte"),"si"] : ["Chiuse","no"])
    : d.interruttori.length===1 ? (accesi ? ["Acceso","si"] : ["Spento","no"])
    : d.interruttori.length ? (accesi ? [accesi+(accesi===1?" acceso":" accesi"),"si"] : ["Spento","no"])
    : ["Attivo","si"];
  const testo = el("span",scritta,"stato-d "+classe);
  r.append(testo);
  if(d.segnale) r.append(barre(d.segnale));
  r.append(el("span",d.tipo,"targa"));
  return r;
}
// solo i casi particolari: per un dato appena aggiornato non serve scrivere niente
const nota = d => d.nota.startsWith("Aggiornato") || d.nota==="In comunicazione" ? null : el("div",d.nota,"nota");

const VENTOLA = '<svg width="28" height="28" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="12" cy="12" r="1.8"/><path d="M12 10.2C9.500 6 11 2.500 14 3.200c2.800.800 2 5-.500 7.600M13.8 12C18 9.500 21.500 11 20.800 14c-.800 2.800-5 2-7.600-.500M12 13.8c2.500 4.200 1 7.700-2 7-2.800-.800-2-5 .500-7.600M10.2 12C6 14.500 2.500 13 3.200 10c.800-2.800 5-2 7.600.500"/></svg>';
const LAMPADINA = '<svg width="28" height="28" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M9 18h6M10 21.500h4M12 2.500a6.500 6.500 0 0 0-4 11.600c.700.600 1 1.300 1 2.100V16h6v-.800c0-.800.300-1.500 1-2.100A6.500 6.500 0 0 0 12 2.500z"/></svg>';
// un comando: classe "leva-d" (interruttore), "presa" (pulsantino) o "tondo" (tessera)
function tasto(d, i, classe, testo){
  const b = el("button", testo, classe+(i.acceso?" on":"")+(i.caldaia?" di-caldaia":"")+(i.sirena?" di-allarme":""));
  b.type = "button"; b.disabled = !d.ok;
  b.setAttribute("role","switch"); b.setAttribute("aria-checked",i.acceso);
  b.setAttribute("aria-label", d.nome+(d.interruttori.length>1?" "+nomePresa(i):""));
  b.title = (d.interruttori.length>1?nomePresa(i)+": ":"")+(i.acceso?"acceso":"spento");
  if(i.caldaia) b.title += " · relè della caldaia";
  if(i.sirena){b.title += " · sirena dell'allarme"; b.setAttribute("aria-disabled","true")}
  b.onclick = async () => {
    const sulMonitor = document.documentElement.hasAttribute("data-tocco");
    if(sulMonitor && (i.caldaia || i.sirena)){await avvisa(i.caldaia?"Relè della caldaia":"Sirena dell'allarme","Si comanda da telefono o computer."); return}
    if(i.sirena){       // grigia: la comanda l'allarme. Se e rimasta accesa la si puo spegnere
      if(!i.acceso){await avvisa("Sirena dell'allarme","Questa presa è associata all'allarme: la comanda solo l'allarme. Per usarla a mano, toglila da Allarme, Impostazioni allarme."); return}
      if(!await finestrella({titolo:"Sirena dell'allarme", ok:"Spegni", annulla:"Chiudi",
          testo:"Questa presa è associata all'allarme ed è accesa. Vuoi spegnerla?"})) return;
    }
    if(i.caldaia){
      const termo = dati.termostato && dati.termostato.attivo ? " Il termostato è inserito e dopo poco potrebbe rimetterlo come serve a lui." : "";
      if(!await finestrella({titolo:"Relè della caldaia", ok:"Sì", annulla:"No", pericolo:true,
          testo:"Questo relè è associato alla caldaia. Lo vuoi "+(i.acceso?"spegnere":"accendere")+" comunque?"+termo})) return;
    }
    b.disabled=true; invia("/api/comando",{id:d.id,dp:i.dp,acceso:!i.acceso}).then(async r=>{if(!r.ok && sulMonitor) avvisa(d.nome, await dettaglio(r))});
  };
  return b;
}
const prese = d => {
  const p = el("div","","prese"), solaUsb = d.interruttori.filter(x=>x.nome.startsWith("switch_usb")).length===1;
  if(d.interruttori.some(i=>i.etichetta)) p.classList.add("con-nomi");
  for(const i of d.interruttori) p.append(tasto(d,i,"presa", i.etichetta || (solaUsb && i.nome.startsWith("switch_usb") ? "USB" : nomePresa(i).replace("Presa ",""))));
  return p;
};
// omino che cammina quando c'e movimento, fermo quando non c'e
const OMINO = {
  true: '<circle cx="38" cy="10" r="7" fill="currentColor"/>'+giallo("M36 21L29 39M36 23L48 32M34 23L22 27L18 37M29 39L42 46L41 60M29 39L23 51L11 58",6)+tratto("M4 22H12M2 33H10",3),
  false: '<circle cx="32" cy="10" r="7" fill="currentColor"/>'+tratto("M32 21V40M32 23L22 38M32 23L42 38M32 40L26 60M32 40L38 60",6)
};
function omino(d, lato){
  const s = el("span","","finestra"+(d.movimento?" mosso":""));
  s.innerHTML = '<svg width="'+lato+'" height="'+lato+'" viewBox="0 0 64 64" aria-hidden="true">'+OMINO[d.movimento]+'</svg>';
  s.title = d.movimento?"Movimento":"Nessun movimento";
  return s;
}
// il sensore di vibrazione: un bottone fermo, con le onde quando lo scuotono
function scuote(d, lato){
  const s = el("span","","finestra"+(d.vibrazione?" mosso":""));
  s.innerHTML = '<svg width="'+lato+'" height="'+lato+'" viewBox="0 0 64 64" aria-hidden="true">'+
    '<rect x="21" y="21" width="22" height="22" rx="7" fill="none" stroke="currentColor" stroke-width="5"/><circle cx="32" cy="32" r="4" fill="currentColor"/>'+
    (d.vibrazione ? '<path d="M12 20Q5 32 12 44M52 20Q59 32 52 44M4 14Q-5 32 4 50M60 14Q69 32 60 50" fill="none" stroke="currentColor" stroke-width="4" stroke-linecap="round"/>' : '')+'</svg>';
  s.title = d.vibrazione?"Vibrazione":"Fermo";
  return s;
}
const maiuscola = t => t.charAt(0).toUpperCase()+t.slice(1);
// il tasto senza fili: un pulsante tondo, con l'anello quando lo premono
function pulsante(d, lato){
  const s = el("span","","finestra"+(d.tasto.adesso?" mosso":""));
  s.innerHTML = '<svg width="'+lato+'" height="'+lato+'" viewBox="0 0 64 64" aria-hidden="true">'+
    '<rect x="11" y="11" width="42" height="42" rx="12" fill="none" stroke="currentColor" stroke-width="5"/>'+
    '<circle cx="32" cy="32" r="'+(d.tasto.adesso?12:9)+'" fill="'+(d.tasto.adesso?'currentColor':'none')+'" stroke="currentColor" stroke-width="5"/></svg>';
  s.title = "Tasto senza fili";
  return s;
}
// quando e stato premuto: le ultime tre volte
function ultimePressioni(d){
  const e = el("div","","ultimo-mov");
  if(!d.tasto.ultime.length){e.append(el("small","Ultima pressione"), el("b","non ancora premuto")); return e}
  const oggi = new Date().toDateString();
  d.tasto.ultime.forEach((x,i)=>{
    const t = new Date(x.quando*1000);
    const quando = t.toLocaleString("it-IT",ore12(t.toDateString()===oggi ? {hour:"2-digit",minute:"2-digit",second:"2-digit"} : {day:"2-digit",month:"2-digit",hour:"2-digit",minute:"2-digit"}));
    if(i===0) e.append(el("small","Ultima pressione"), el("b",maiuscola(x.cosa)), el("small",quando));
    else e.append(el("small",maiuscola(x.cosa.replace(/^premuto /,""))+" · "+quando));
  });
  return e;
}
function fa(secondi){
  const m = Math.floor(secondi/60), h = Math.floor(m/60), g = Math.floor(h/24);
  return m<1 ? "meno di un minuto fa" : m<60 ? (m===1?"1 minuto fa":m+" minuti fa") : h<24 ? (h===1?"1 ora fa":h+" ore fa") : (g===1?"1 giorno fa":g+" giorni fa");
}
function ultimoMovimento(d){
  const quando = d.ultimo_movimento ? new Date(d.ultimo_movimento*1000).toLocaleString("it-IT",ore12({day:"2-digit",month:"2-digit",year:"numeric",hour:"2-digit",minute:"2-digit",second:"2-digit"})) : "non ancora registrato";
  const e = el("div","","ultimo-mov");
  e.append(el("small",d.vibrazione!=null ? "Ultima vibrazione" : "Ultimo movimento"), el("b",quando));
  return e;
}
function finestra(d, lato){
  const s = el("span","","finestra");
  const tipo = d.apertura || "finestra";
  s.innerHTML = disegnoApertura(tipo, +(document.documentElement.dataset["icona_"+tipo] || 1), d.contatto, lato);
  s.title = NOMI_APERTURA[tipo][0]+(d.contatto?" aperta":" chiusa");
  if(tipo==="cancello" || tipo==="basculante") s.title = s.title.slice(0,-1)+"o";
  return s;
}

let fermaFino = 0;      // finche si muove un cursore la pagina non si ridisegna
function tinta2hex(h){
  const f = n => {const k = (n+h/60)%6; return Math.round(255*(1-Math.max(0,Math.min(k,4-k,1)))).toString(16).padStart(2,"0")};
  return "#"+f(5)+f(3)+f(1);
}
function hex2tinta(x){
  const [r,g,b] = [1,3,5].map(i=>parseInt(x.slice(i,i+2),16)/255), M = Math.max(r,g,b), m = Math.min(r,g,b);
  if(M===m) return 0;
  const h = M===r ? (g-b)/(M-m) : M===g ? 2+(b-r)/(M-m) : 4+(r-g)/(M-m);
  return Math.round((h*60+360)%360);
}
function pannelloLuce(d){
  const r = el("div","","luci-scheda"), base = "/api/dispositivi/"+encodeURIComponent(d.id)+"/impostazioni";
  const manda = async (v, valore) => {
    fermaFino = Date.now()+1200; v.valore = valore;
    const x = await invia(base,{dp:v.dp, valore:valore}).catch(()=>null);
    if(!x || !x.ok) avvisa(d.nome, x ? await dettaglio(x) : "Sistema non raggiungibile");
  };
  for(const v of d.luce){
    if(v.tipo==="sino"){
      const b = bottone(v.nome+(v.valore===null?"":v.valore?": acceso":": spento"), v.valore?"giallo":"", ()=>{const n = !v.valore; manda(v,n); b.className = "btn "+(n?"giallo":""); b.textContent = v.nome+(n?": acceso":": spento")});
      r.append(b); continue;
    }
    const l = el("label",v.nome), s = el("input"); s.type = "range";
    if(v.tipo==="colore"){
      s.className = "cursore arcobaleno"; s.min = 0; s.max = 359; s.value = v.valore ? hex2tinta(v.valore) : 0;
      s.onchange = () => manda(v, tinta2hex(Number(s.value)));
    }else{
      s.className = "cursore"; s.min = v.min; s.max = v.max; s.step = v.passo; s.value = v.valore ?? v.min;
      s.onchange = () => manda(v, Number(s.value));
    }
    s.setAttribute("aria-label", v.nome+" di "+d.nome);
    s.onpointerdown = s.oninput = () => {fermaFino = Date.now()+6000};
    l.append(s); r.append(l);
  }
  return r;
}
function scheda(d, gruppo){
  const stile = stileScheda();
  const acceso = d.ok && d.interruttori.some(i=>i.acceso);
  const c = el("div","","c t-"+stile+(d.ok?"":" ko")+(acceso?" acceso":""));
  const nome = el("div",d.nome,"nome"), menu = comandiScheda(d,gruppo,c);
  if(d.senza_nome) nome.append(el("small",d.indirizzo,"indirizzo"));      // per riconoscerlo nella mappa di Zigbee2MQTT
  if(stile==="tessere"){
    const testa = el("div","","testa"), sotto = el("div");
    let icona;
    if(d.interruttori.length===1){ icona = tasto(d,d.interruttori[0],"tondo",""); icona.innerHTML = d.genere==="luce" ? LAMPADINA : d.genere==="fancoil" ? VENTOLA : d.genere==="valvola" ? VALVOLA : POWER }
    else{
      icona = el("span","","tondo"+(d.contatto||d.movimento||d.vibrazione?" aperta":""));
      if(d.contatto!==null) icona.append(finestra(d,30)); else if(d.movimento!==null) icona.append(omino(d,34)); else if(d.vibrazione!=null) icona.append(scuote(d,34)); else if(d.tasto) icona.append(pulsante(d,34)); else icona.innerHTML = d.genere==="valvola" ? VALVOLA : d.tipo==="Gateway" ? RETE : d.interruttori.length ? POWER     // il simbolo di accensione solo se c'è qualcosa da accendere
        : d.misure.some(m=>m.startsWith("Temperatura") || m.startsWith("Umidità")) ? TERMOMETRO : SENSORE;
    }
    testa.append(icona, menu);
    sotto.className = "sotto";
    const fondo = el("div","","fondo"), n = nota(d);
    sotto.append(nome, rigaStato(d));
    if(n) sotto.append(n);
    if(d.misure.length) fondo.append(misurini(d));
    if(d.interruttori.length>1) fondo.append(prese(d));
    if(fondo.childElementCount) sotto.append(fondo);
    c.append(testa, sotto);
  }else if(stile==="righe"){
    const x = el("div","","x"), n = nota(d); x.append(nome, rigaStato(d)); if(n) x.append(n); c.append(x);
    if(d.contatto!==null){c.append(finestra(d,30))}
    else if(d.movimento!==null){c.append(omino(d,34))}
    else if(d.vibrazione!=null){c.append(scuote(d,34))}
    else if(d.tasto){c.append(pulsante(d,34))}
    if(d.interruttori.length===1) c.append(tasto(d,d.interruttori[0],"leva-d",""));
    else if(d.interruttori.length>1) c.append(prese(d));
    c.append(menu);
    if(d.misure.length) c.append(misurini(d));
  }else{
    const testa = el("div","","testa"), corpo = el("div","","corpo");
    testa.append(el("span","","pallino"), nome, menu);
    if(d.misure.length){const g = misurini(d); g.style.marginBottom = "10px"; corpo.append(g)}
    if(d.contatto!==null){
      const r = el("div","","riga"); r.append(el("span",d.contatto?"Aperta":"Chiusa"), finestra(d,38)); corpo.append(r);
    }
    if(d.movimento!==null){
      const r = el("div","","riga"); r.append(el("span",d.movimento?"Movimento":"Nessun movimento"), omino(d,38)); corpo.append(r);
    }
    if(d.vibrazione!=null){
      const r = el("div","","riga"); r.append(el("span",d.vibrazione?"Vibrazione":"Fermo"), scuote(d,38)); corpo.append(r);
    }
    if(d.tasto){
      const r = el("div","","riga"); r.append(el("span",d.tasto.adesso?maiuscola(d.tasto.ultime[0].cosa):"In attesa"), pulsante(d,38)); corpo.append(r);
    }
    for(const i of d.interruttori){
      const r = el("div","","riga"+(d.interruttori.length>1?" multi":""));
      r.append(el("span", d.interruttori.length>1 ? nomePresa(i) : (d.genere==="valvola" ? (i.acceso?"Aperta":"Chiusa") : i.acceso?"Acceso":"Spento")), tasto(d,i,"leva-d",""));
      corpo.append(r);
    }
    const n = nota(d); if(n) corpo.append(n);
    corpo.append(rigaStato(d));
    c.append(testa, corpo);
  }
  if(d.interruttori.some(i=>i.caldaia)){
    nome.append(el("small","Relè della caldaia","indirizzo"));
    if(d.interruttori.length===1) c.classList.add("caldaia");
  }
  if(d.interruttori.some(i=>i.sirena)) nome.append(el("small","Sirena dell'allarme","indirizzo"));
  if((d.luce||[]).length){ c.classList.add("grande"); c.append(pannelloLuce(d)) }
  // in fondo, centrato, tutto cio che dice "quando"
  const piede = el("div","","piede");
  if(d.movimento!==null || d.vibrazione!=null) piede.append(ultimoMovimento(d));
  if(d.tasto) piede.append(ultimePressioni(d));
  if(d.eta!==null) piede.append(rigaEta(d));
  const vecchia = c.querySelector(".nota");     // anche "Ultimo stato noto" va qui
  if(vecchia && vecchia.textContent==="Ultimo stato noto") piede.append(vecchia);
  if(piede.childElementCount) c.append(piede);
  return c;
}

function sezione(prima, gialla, elenco){
  if(!elenco.length) return;
  const h = el("h2",prima+" "); h.append(el("span",gialla,"giallo"));
  const g = el("div","","griglia g-"+stileScheda()); const gruppo = elenco.map(d=>d.id);
  if(pagina==="valvole" && elenco.every(d=>d.situazione)) g.className = "griglia g-valvole";
  g.append(...elenco.map(d=> pagina==="valvole" && d.situazione ? schedaValvola(d,gruppo) : scheda(d,gruppo)));
  $("#vista").append(h,g);
}

// la scheda di una valvola nella pagina Valvole: quasi quadrata, con lo stato nel cerchio al centro
function schedaValvola(d, gruppo){
  const s = d.situazione, i = d.interruttori[0], moto = d.ok && s.in_moto!==null, sua = !!s.associata.length;
  const c = el("div","","c vc"+(d.ok?"":" ko"));
  const ora = t => new Date(t*1000).toLocaleTimeString("it-IT",ore12({hour:"2-digit",minute:"2-digit"}));

  const testa = el("div","","vc-testa"), chi = el("div"), sotto = el("div","","vc-sotto");
  chi.append(el("div",d.nome,"nome"), sotto);
  if(d.senza_nome) chi.append(el("small",d.indirizzo,"indirizzo"));
  if(!d.ritardo && !d.muta && d.sentito!==null) chi.append(el("div","🕒 Aggiornato "+fa(d.sentito),"eta"));
  sotto.textContent = d.misure.map(misura).filter(x=>x.etichetta==="Temperatura" || x.etichetta==="Batteria")
    .map(x=>x.etichetta==="Temperatura" ? x.valore : x.etichetta+" "+x.valore).join("  ·  ");
  testa.append(chi, comandiScheda(d,gruppo,c));

  const stato = !d.ok || d.muta ? "ko" : moto ? "moto" : s.aperta===null ? "boh" : s.aperta ? "si" : "no";
  const q = el("div","","vc-quadrante valv-stato"), icona = el("span","","vc-icona");
  q.dataset.stato = stato; icona.innerHTML = VALVOLA;
  // l'arco verde dice anche quanto e aperta, se la testina lo fa sapere
  q.style.setProperty("--p", stato==="si" && s.percento!==null ? Math.max(6, s.percento) : 100);
  q.append(el("i","","vc-arco"), icona, el("b", !d.ok ? "OFFLINE" : d.muta ? "NON RISPONDE" : moto ? (s.in_moto ? "IN APERTURA" : "IN CHIUSURA")
    : s.aperta===null ? (s.gradi===null ? "NON SI SA" : "A "+gradi(s.gradi)) : s.aperta ? "APERTA" : "CHIUSA"));
  c.append(testa, q);

  const guai = el("div","","vc-guai");
  if(moto && s.da_quanto>=180) guai.append(el("div","Nessun riscontro da "+Math.floor(s.da_quanto/60)+" min"));
  if(s.non_consegnato) guai.append(el("div","Zigbee2MQTT alle "+ora(s.non_consegnato)+": comando non consegnato."));
  const diario = d.diario;
  if(diario && diario.fermo) guai.append(el("div","Sulla testina il riscaldamento risulta fermo (heating stop)."));
  if(diario && diario.errore) guai.append(el("div","La testina segnala "+diario.errore+". Premi il tasto Boost sulla testina, controlla che sia avvitata bene sulla valvola e rifai l'adattamento (ADA)."));
  if(d.ritardo || d.muta) guai.append(el("div","Non si fa sentire: ultimo segnale "+fa(d.muta?d.sentito:d.eta)+". Controlla pila e distanza."));
  if(guai.childElementCount) c.append(guai);

  const tasti = el("div","","valv-tasti");
  const adesso = moto ? s.in_moto : d.prova ? d.prova.aperta : s.aperta;
  for(const [valore,nome] of [[true,"Apri"+(d.testina?" · 30°":"")],[false,"Chiudi"+(d.testina?" · 5°":"")]]){
    const b = bottone(nome, adesso===valore?"giallo":"", async()=>{
      for(const x of tasti.children) x.disabled = true;
      const x = await invia("/api/valvola",{id:d.id, aperta:valore, dp:i?i.dp:""}).catch(()=>null);
      if(!x || !x.ok) await avvisa("Valvola", x ? await dettaglio(x) : "Sistema non raggiungibile");
      for(const y of tasti.children) y.disabled = false;
      await aggiorna();
    });
    // se la comanda il termostato i tasti sono spenti: basta vederli grigi
    b.disabled = !d.ok || sua; b.setAttribute("aria-pressed", adesso===valore); tasti.append(b);
    if(sua) b.title = "La comanda il termostato ("+s.associata.join(", ")+")";
  }

  const piede = el("div","","vc-piede");
  const inviato = diario && diario.inviato;
  piede.append(el("span", !inviato ? "" : inviato.ok ? "Inviato: "+gradi(inviato.gradi)+" alle "+ora(inviato.quando) : "Invio NON riuscito alle "+ora(inviato.quando), inviato && !inviato.ok ? "rosso-t" : ""));
  if(d.segnale) piede.append(barre(d.segnale));
  c.append(tasti);
  if(inviato || d.segnale) c.append(piede);
  return c;
}
// ------- pagine Luci e Prese: i dispositivi di quel genere, stanza per stanza
const GENERI = {luce:{uno:"Luce", tanti:"luci", titolo:"Luci", altro:"Aggiungi luci"}, presa:{uno:"Presa", tanti:"prese", titolo:"Prese", altro:"Aggiungi prese"},
  fancoil:{uno:"Fancoil", art:"un", tanti:"fancoil", titolo:"Fancoil", altro:"Aggiungi fancoil"},
  valvola:{uno:"Valvola", tanti:"valvole", titolo:"Valvole", altro:"Aggiungi valvole"}};
function paginaGenere(genere){
  // fra i fancoil stanno anche quelli gia associati come tali a una stanza del termostato
  const stanzeFan = new Set(genere!=="fancoil" || !dati.termostato ? [] : dati.termostato.zone.flatMap(z=>z.attuatori.filter(a=>a.tipo==="fancoil").map(a=>a.id)));
  const g = GENERI[genere], miei = dati.dispositivi.filter(d=>d.genere===genere || (!d.genere && stanzeFan.has(d.id))), barra = el("div","","azioni");
  barra.style.marginBottom = "14px"; barra.append(bottone("+ "+g.altro,"giallo",()=>aggiungiGenere(genere)));
  $("#vista").append(barra);
  if(!miei.length){$("#vista").append(el("div",document.documentElement.hasAttribute("data-tocco") ? "Non ci sono ancora "+g.tanti+". Si aggiungono da telefono o computer."
    : "Non ci sono ancora "+g.tanti+". Premi «"+g.altro+"», scegli il dispositivo e la stanza.","riquadro")); return}
  for(const s of dati.stanze.stanze) sezione(g.titolo, s.nome, miei.filter(d=>s.dispositivi.includes(d.id)));
  sezione(g.titolo, "senza stanza", miei.filter(d=>!stanzaDi(d.id)));
}
async function aggiungiGenere(genere){
  const g = GENERI[genere], caldaia = new Set(dati.termostato.caldaia.map(r=>r.id));
  const liberi = dati.dispositivi.filter(d=>(d.interruttori.length || (genere==="valvola" && d.testina)) && d.tipo!=="Gateway" && d.genere!==genere && !caldaia.has(d.id));
  const c = el("div","","associa-lista");
  const spunte = liberi.map(d=>{
    const l = el("label","","scelta-d"), s = el("input"); s.type = "checkbox";
    l.append(s, el("span",d.nome+(d.genere?" (ora: "+GENERI[d.genere].uno+")":""))); c.append(l); return [d.id, s];
  });
  if(!liberi.length) c.append(el("div","Nessun dispositivo da aggiungere. Puoi cercarne uno nuovo.","muto"));
  const stanza = scelte([["","Lascia dov'è"], ...dati.stanze.stanze.map(s=>[s.id,s.nome]), ["+","Nuova stanza..."]]);
  const nome = el("input"); nome.type = "text"; nome.maxLength = 25; nome.placeholder = "Es. Salone";
  const modulo = el("div","","modulo"), nuova = campo("Nome della nuova stanza",nome); nuova.hidden = true;
  modulo.append(campo("In quale stanza?",stanza), nuova); stanza.onchange = () => {nuova.hidden = stanza.value!=="+"};
  c.append(modulo, bottone("Cerca un dispositivo nuovo","",()=>{$("#avviso").close("no"); $("#add").click()}));
  if(!await finestrella({titolo:g.altro, ok:"Aggiungi", extra:c, testo:"Scegli cosa è "+(g.art||"una")+" "+g.uno.toLowerCase()+" e dove si trova."})) return;
  const ids = spunte.filter(([,s])=>s.checked).map(([id])=>id);
  if(!ids.length){avvisa(g.altro,"Non hai spuntato nessun dispositivo."); return}
  let dove = stanza.value;
  if(dove==="+"){
    const n = nome.value.trim();
    if(!n){avvisa(g.altro,"Scrivi il nome della nuova stanza."); return}
    const gia = () => dati.stanze.stanze.find(s=>s.nome.toLowerCase()===n.slice(0,25).toLowerCase());
    if(!gia()){ if(!await chiedi("/api/stanze",{id:"", nome:n},"Stanza")) return; await aggiorna() }
    dove = gia() ? gia().id : "";
  }
  if(!await chiedi("/api/genere",{ids:ids, genere:genere},g.altro)) return;
  if(dove) for(const id of ids) if(!await chiedi("/api/stanze/sposta",{dispositivo:id, stanza:dove},"Stanza")) break;
  await aggiorna();
}

const stanzaDi = id => dati.stanze.stanze.find(s=>s.dispositivi.includes(id));
let stanzaScelta = "", modificaStanze = false, importoChiesto = false;
try{stanzaScelta = localStorage.getItem("stanza")||""}catch(e){}

function filtroStanze(tutti){
  const stanze = dati.stanze.stanze, s = stanze.find(x=>x.id===stanzaScelta);
  if(stanze.length){
    const barra = el("div","","azioni filtro");
    for(const [id,nome] of [["","Tutte"], ...stanze.map(x=>[x.id,x.nome])]){
      const b = bottone(nome, (s?s.id:"")===id?"giallo":"", ()=>{stanzaScelta = id; try{localStorage.setItem("stanza",id)}catch(e){} disegna()});
      b.setAttribute("aria-pressed",(s?s.id:"")===id); barra.append(b);
    }
    $("#vista").append(barra);
  }
  if(!s) return tutti;
  const scelti = tutti.filter(d=>s.dispositivi.includes(d.id));
  if(!scelti.length) $("#vista").append(el("div","In questa stanza non ci sono ancora dispositivi: usa il menu ☰ di una scheda, poi Sposta in stanza.","riquadro"));
  return scelti;
}

function sensoriOrdinati(){
  const posto = new Map(dati.stanze.ordine_sensori.map((id,n)=>[id,n]));
  return [...dati.dispositivi].sort((a,b)=>(posto.get(a.id)??1e6)-(posto.get(b.id)??1e6));
}
// l'ordine si vede subito, il salvataggio segue
async function salvaOrdine(stanze, sensori){
  dati.stanze.stanze = stanze; dati.stanze.ordine_sensori = sensori; disegna();
  const esito = el("span","","muto salvo"), da = Date.now(); esito.append(el("span","","gira"),"Salvo...");
  $("#vista .barra")?.append(esito);
  let ok = false;
  try{ok = (await invia("/api/stanze/ordine",{stanze:stanze.map(s=>s.id), sensori:sensori})).ok}catch(e){}
  await new Promise(f=>setTimeout(f, Math.max(0, 700-(Date.now()-da))));
  esito.replaceChildren(ok?"✓ Salvato":"Non salvato");
}
let riordinando = false;
function spostaSensore(id, gruppo, dove){       // le voci "Sposta prima/dopo" nella pagina Sensori
  const nuovo = gruppo.filter(x=>x!==id), qui = new Set(gruppo); let k = 0;
  nuovo.splice(Math.max(0, Math.min(dove, nuovo.length)), 0, id);
  salvaOrdine(dati.stanze.stanze, sensoriOrdinati().map(d=>qui.has(d.id)?nuovo[k++]:d.id));
  return nuovo;
}
// Le tre lineette: si trascina "pezzo" fra i suoi fratelli, col dito o col mouse; anche con le frecce della tastiera.
function lineette(nome, pezzo, classe, fine, durante, tocco){     // con "tocco": tocco = menu, tieni premuto = sposta
  const b = el("button","☰","maniglia presa-ordine"); b.type = "button";
  b.title = tocco ? "Tocca per il menu, tieni premuto per spostare" : "Trascina per spostare";
  b.setAttribute("aria-label",(tocco?"Menu di ":"Sposta ")+nome);
  let trascina = false;
  if(tocco){ b.onclick = () => {if(!trascina) tocco()}; b.oncontextmenu = e => e.preventDefault() }
  const fratelli = () => [...pezzo.parentElement.children].filter(x=>x.classList.contains(classe));
  const porta = altro => {if(altro && altro!==pezzo){const v = fratelli(); if(v.indexOf(pezzo)<v.indexOf(altro)) altro.after(pezzo); else altro.before(pezzo)}};
  b.onpointerdown = e => {
    if(e.button>0) return;
    e.preventDefault(); riordinando = true; const prima = fratelli().indexOf(pezzo);
    trascina = false;
    const inizia = () => {if(trascina) return; trascina = true; pezzo.classList.add("preso"); durante?.(true)};
    const attesa = tocco ? setTimeout(inizia,350) : null;
    if(!tocco) inizia();
    const muovi = m => {
      if(!trascina){ if(Math.hypot(m.clientX-e.clientX, m.clientY-e.clientY)<8) return; inizia() }
      if(m.clientY<60) scrollBy(0,-14); else if(m.clientY>innerHeight-60) scrollBy(0,14);
      porta(fratelli().find(x=>{const r = x.getBoundingClientRect(); return m.clientX>=r.left && m.clientX<=r.right && m.clientY>=r.top && m.clientY<=r.bottom}));
    };
    const molla = () => {
      removeEventListener("pointermove",muovi); removeEventListener("pointerup",molla); removeEventListener("pointercancel",molla);
      clearTimeout(attesa); riordinando = false;
      if(!trascina) return;          // un semplice tocco: ci pensa onclick
      pezzo.classList.remove("preso"); durante?.(false);
      if(fratelli().indexOf(pezzo)!==prima) fine(); else disegna();
    };
    addEventListener("pointermove",muovi); addEventListener("pointerup",molla); addEventListener("pointercancel",molla);
  };
  b.onkeydown = e => {
    const passo = {ArrowUp:-1,ArrowLeft:-1,ArrowDown:1,ArrowRight:1}[e.key]; if(!passo) return;
    e.preventDefault(); const altro = fratelli()[fratelli().indexOf(pezzo)+passo]; if(altro){porta(altro); b.blur(); fine()}
  };
  return b;
}
async function chiediNome(titolo, prima, id){
  const nome = await finestrella({titolo:titolo, testo:"Nome della stanza (lo vedrai anche nell'app Tuya).", valore:prima, ok:"Salva"});
  if(nome===null || nome===false || !String(nome).trim()) return;
  if(await chiedi("/api/stanze",{id:id, nome:String(nome)},"Stanza")) await aggiorna();
}

function paginaSensori(){
  const stanze = dati.stanze.stanze, sensori = sensoriOrdinati(), vista = $("#vista");
  if(!dati.stanze.importate && !importoChiesto){       // la prima volta le stanze arrivano dall'app
    importoChiesto = true; chiedi("/api/stanze/importa",null,"Stanze").then(ok=>{if(ok) aggiorna()});
  }
  const barra = el("div","","azioni barra");
  const importa = bottone("Importa dall'app","",async()=>{if(await chiedi("/api/stanze/importa",null,"Stanze")) await aggiorna()});
  barra.append(bottone(modificaStanze?"✓ Fine":"Modifica stanze", modificaStanze?"giallo":"", ()=>{modificaStanze = !modificaStanze; disegna()}),
    bottone("+ Nuova stanza","",()=>chiediNome("Nuova stanza","","")), importa);
  vista.append(barra);
  const sparsi = sensori.filter(d=>!stanze.some(s=>s.dispositivi.includes(d.id)));
  const gruppi = stanze.map((s,n)=>({s:s, n:n, elenco:sensori.filter(d=>s.dispositivi.includes(d.id))}));
  if(sparsi.length) gruppi.push({s:null, elenco:sparsi});
  // elenco a discesa per cambiare stanza a un dispositivo
  const cambiaStanza = (d, s, riga) => {
    const scelta = scelte([["","Senza stanza"], ...stanze.map(v=>[v.id,v.nome])]);
    scelta.value = s?s.id:""; scelta.setAttribute("aria-label","Stanza di "+d.nome);
    scelta.onchange = async()=>{
      const attesa = el("span","","muto"); attesa.append(el("span","","gira"),"Salvo..."); riga.append(attesa); scelta.disabled = true;
      await chiedi("/api/stanze/sposta",{dispositivo:d.id, stanza:scelta.value},"Stanza");
      attesa.remove(); scelta.blur(); await aggiorna();
    };
    return scelta;
  };
  const lista = el("div","","stanze-lista"); vista.append(lista);
  // dopo un trascinamento si rilegge l'ordine dalla pagina
  const ordineStanze = () => salvaOrdine([...lista.querySelectorAll(".blocco-stanza")].map(x=>stanze.find(s=>s.id===x.dataset.id)), sensori.map(d=>d.id));
  for(const {s,elenco} of gruppi){
    const blocco = el("div","",s?"blocco-stanza":"senza-stanza"), testa = el("div","","testa-stanza"), h = el("h2");
    if(s) blocco.dataset.id = s.id;
    const titolo = el("div","","titolo-stanza");
    if(s) titolo.append(lineette("la stanza "+s.nome, blocco, "blocco-stanza", ordineStanze, attivo=>lista.classList.toggle("compatta",attivo)));
    h.append(el("span", s?s.nome:"Senza stanza", "giallo")); titolo.append(h); testa.append(titolo);
    if(modificaStanze && s){
      const t = el("div","","azioni");
      t.append(bottone("Rinomina","",()=>chiediNome("Rinomina stanza", s.nome, s.id)),
        bottone("Elimina","rosso",async()=>{
          if(await finestrella({titolo:"Elimina stanza", pericolo:true, ok:"Elimina", testo:"Eliminare "+s.nome+"? Sparisce anche dall'app Tuya. I dispositivi restano, senza stanza."})
             && await chiedi("/api/stanze/elimina",{id:s.id},"Stanza")) await aggiorna();
        }));
      testa.append(t);
    }
    blocco.append(testa); lista.append(blocco);
    if(!elenco.length){blocco.append(el("div","Nessun dispositivo in questa stanza.","muto")); continue}
    const g = el("div","","griglia g-"+stileScheda());
    // il nuovo ordine della stanza prende, nell'elenco generale, i posti che aveva quello vecchio
    const ordineQui = () => {
      const nuovi = [...g.children].map(x=>x.dataset.id), qui = new Set(nuovi); let k = 0;
      salvaOrdine(stanze, sensori.map(d=>qui.has(d.id)?nuovi[k++]:d.id));
    };
    for(const d of elenco){
      const x = el("div","","posto"), c = scheda(d,[d.id]); x.dataset.id = d.id; x.append(c);
      // una sola maniglia: quella del menu diventa anche la presa per spostare (l'ingranaggio resta)
      c.querySelector(".maniglia:not(.imposta)").replaceWith(lineette(d.nome, x, "posto", ordineQui, null,
        () => apriMenu(d, elenco.map(v=>v.id), spostaSensore)));
      if(modificaStanze){const riga = el("div","","sposta"); riga.append(cambiaStanza(d,s,riga)); x.append(riga)}
      g.append(x);
    }
    blocco.append(g);
  }
  if(!sensori.length) vista.append(el("div","Nessun dispositivo trovato.","riquadro"));
}

let scenari = null, erroreScenari = "", esitoScenari = "", carico = false;
async function caricaScenari(){
  if(carico) return;
  carico = true; erroreScenari = ""; esitoScenari = ""; disegna();
  try{
    const r = await fetch("/api/scenari-tuya"); const j = await r.json();
    if(r.ok) scenari = j.scenari; else erroreScenari = j.detail;
  }catch(e){erroreScenari = "Sistema non raggiungibile"}
  carico = false; disegna();
}
async function avviaScenario(s){
  esitoScenari = "Avvio "+s.nome+"..."; disegna();
  const r = await invia("/api/scenari-tuya/avvia",{id:s.id});
  const j = await r.json().catch(()=>({}));
  esitoScenari = j.messaggio || j.detail || "Errore"; disegna();
}
async function eliminaScenario(s){
  const dettaglio = s.dispositivi ? " (comanda: "+s.dispositivi+")" : "";
  if(!await finestrella({titolo:"Elimina scenario", pericolo:true, ok:"Elimina",
      testo:"Eliminare lo scenario "+s.nome+dettaglio+"? Sparisce anche dall'app Tuya e non si può recuperare."})) return;
  esitoScenari = "Elimino "+s.nome+"..."; disegna();
  const r = await invia("/api/scenari-tuya/elimina",{id:s.id});
  const j = await r.json().catch(()=>({}));
  if(r.ok) scenari = scenari.filter(x=>x.id!==s.id);
  esitoScenari = j.messaggio || j.detail || "Errore"; disegna();
}
let opzioni = null, passi = [], nomeScenario = "", casaScenario = "";
async function apriNuovoScenario(){
  esitoScenari = "Preparo il modulo..."; disegna();
  const r = await fetch("/api/scenari-tuya/opzioni"); const j = await r.json().catch(()=>({}));
  esitoScenari = "";
  if(!r.ok){esitoScenari = j.detail || "Errore"; disegna(); return}
  opzioni = j; passi = []; nomeScenario = ""; casaScenario = j.case.length ? j.case[0].id : "";
  disegna();
}
function moduloScenario(){
  const f = el("div","","riquadro"); f.id = "nuovo-scenario";
  f.append(el("h3","Nuovo scenario"));
  if(!opzioni.comandi.length){f.append(el("div","Nessun dispositivo comandabile: premi Sincronizza.")); return f}
  const nome = el("input"); nome.placeholder = "Es. Esco di casa"; nome.maxLength = 40; nome.value = nomeScenario;
  nome.oninput = () => nomeScenario = nome.value;
  const cosa = scelte(opzioni.comandi.map((c,n)=>[n,c.nome])), azione = scelte([["1","Accendi"],["0","Spegni"]]);
  const attesa = el("input"); attesa.type = "number"; attesa.min = 0; attesa.max = 3600; attesa.value = 0;
  const g = el("div","","modulo");
  g.append(campo("Nome dello scenario",nome));
  if(opzioni.case.length>1){
    const c = scelte(opzioni.case.map(x=>[x.id,x.nome])); c.value = casaScenario; c.onchange = () => casaScenario = c.value;
    g.append(campo("Casa",c));
  }
  g.append(campo("Dispositivo",cosa), campo("Azione",azione), campo("Aspetta prima (secondi)",attesa));
  const lista = el("ol");
  const elenca = () => lista.replaceChildren(...passi.map((x,n)=>{
    const li = el("li", (x.attesa?"dopo "+x.attesa+" s: ":"")+(x.acceso?"accendi ":"spegni ")+x.nome+" ");
    li.append(bottone("Togli","",()=>{passi.splice(n,1); elenca()}));
    return li;
  }));
  elenca();
  const t = el("div","","azioni");
  t.append(bottone("+ Aggiungi comando","",()=>{
      const c = opzioni.comandi[cosa.value];
      passi.push({id:c.id, dp:c.dp, nome:c.nome, acceso:azione.value==="1", attesa:parseInt(attesa.value)||0}); elenca();
    }),
    bottone("Salva su Tuya","giallo",async()=>{
      if(!passi.length) return avvisa("Manca un comando",'Premi prima "Aggiungi comando".');
      const r = await invia("/api/scenari-tuya/crea",{nome:nomeScenario, casa:casaScenario, passi:passi});
      const j = await r.json().catch(()=>({}));
      if(!r.ok) return avvisa("Non creato", typeof j.detail==="string"?j.detail:"Dati non validi");
      opzioni = null; await caricaScenari(); esitoScenari = j.messaggio; disegna();
    }),
    bottone("Annulla","",()=>{opzioni = null; $("#vista").replaceChildren(); disegna()}));
  f.append(g, lista, t);
  return f;
}

let daScenario = null;      // scenario da far partire all'alba o al tramonto
function paginaScenari(){
  const h = el("h2","Scenari "); h.append(el("span","app Tuya","giallo"));
  const agg = el("button", carico?"Carico...":"Aggiorna elenco","btn"); agg.disabled = carico; agg.onclick = caricaScenari;
  const barra = el("div","","azioni"); barra.append(bottone("+ Nuovo scenario","giallo",apriNuovoScenario), agg);
  $("#vista").append(h, barra);
  if(opzioni) $("#vista").append(moduloScenario());
  if(erroreScenari) $("#vista").append(el("div",erroreScenari,"riquadro"));
  if(esitoScenari) $("#vista").append(el("p",esitoScenari,"giallo"));
  if(scenari && !scenari.length) $("#vista").append(el("div",'Nessuno scenario "Tocca per eseguire" trovato.',"riquadro"));
  const g = el("div","","griglia"); g.style.marginTop = "14px";
  for(const s of scenari || []){
    const c = el("div","","c t-scena"), sopra = el("div"), t = el("div","","azioni");
    const b = el("button","Avvia","btn giallo"); b.onclick = () => avviaScenario(s);
    const via = el("button","Elimina","btn"); via.onclick = () => eliminaScenario(s);
    const aSole = el("button","☀ Alba e tramonto","btn"); aSole.onclick = () => {daScenario = s; vaiA("automazioni")};
    t.append(b,aSole,via); sopra.append(el("div",s.nome,"nome"), el("div",s.dispositivi?"Comanda: "+s.dispositivi:s.nome_casa,"muto")); c.append(sopra,t); g.append(c);
  }
  $("#vista").append(g);
}

function campo(testo, controllo){const l=el("label",testo); l.append(controllo); return l}
function scelte(voci){const s=el("select"); for(const [v,t] of voci){const o=el("option",t); o.value=v; s.append(o)} return s}

const gradi = t => t===null||t===undefined ? "--" : t.toFixed(1).replace(".",",")+"°";
const GIORNI = ["Lun","Mar","Mer","Gio","Ven","Sab","Dom"];
const MODI = [["programma","Programma"],["manuale","Manuale"]];
let zonaAperta = null;      // la stanza che si sta modificando ("" = nuova)

function releDisponibili(){
  const v = [];
  for(const d of dati.dispositivi) for(const i of d.interruttori)
    v.push([d.id+"|"+i.dp, d.nome+(d.interruttori.length>1?" ("+nomePresa(i)+")":"")]);
  return v;
}
// elenco di rele con "+ Aggiungi": usato per la caldaia e per le stanze
function sceltaRele(iniziali, conQuando){
  const blocco = el("div"), righe = el("div");
  const aggiungi = r => {
    const x = el("div","","modulo rigarele"), voci = releDisponibili(), chiave = r ? r.id+"|"+r.dp : null;
    if(chiave && !voci.some(v=>v[0]===chiave)) voci.push([chiave,"Relè non raggiungibile"]);
    x.rele = scelte(voci); if(chiave) x.rele.value = chiave;
    x.quando = scelte([["freddo","Se fa freddo"],["raggiunta","A temperatura"]]);
    if(r) x.quando.value = r.quando;
    const q = campo("Si chiude",x.quando); q.hidden = !conQuando;
    x.tipo = scelte([["valvola","Valvola termosifone"],["fancoil","Fan coil"],["rele","Altro relè"]]);
    x.tipo.value = r && r.tipo ? r.tipo : (conQuando?"valvola":"rele");
    const tp = campo("Cosa comanda",x.tipo); tp.hidden = !conQuando;
    const via = bottone("✕","rosso",()=>x.remove()); via.title = "Togli questo relè";
    x.append(campo("Relè",x.rele), tp, q, via); righe.append(x);
  };
  iniziali.forEach(aggiungi);
  blocco.append(righe, bottone("+ Aggiungi relè","",()=>aggiungi()));
  blocco.leggi = () => [...righe.children].filter(x=>x.rele.value).map(x=>{const [id,dp] = x.rele.value.split("|"); return {id:id, dp:dp, quando:x.quando.value, tipo:x.tipo.value}});
  return blocco;
}
async function mandaTermostato(url, corpo){
  const r = await invia(url, corpo);
  if(!r.ok){const j = await r.json().catch(()=>({})); avvisa("Termostato", typeof j.detail==="string"?j.detail:"Dati non validi"); return false}
  await aggiorna();
  return true;
}

// una testina sta in una stanza sola: il nome dell'altra stanza che ce l'ha gia
function testinaPresa(id, mia){
  const x = dati.termostato.zone.find(x=>x.id!==mia && (x.testine||[]).includes(id));
  return x ? x.nome : null;
}
// "+ Associa": una finestra con una sola domanda, cosa accendere quando fa freddo
async function associa(z){
  const t = dati.termostato, c = el("div","","associa-lista"), righe = [];
  const riga = (testo, segnata) => {
    const l = el("label","","scelta-d"), s = el("input"); s.type = "checkbox"; s.checked = segnata;
    l.append(s, el("span",testo)); c.append(l); return s;
  };
  const riassunto = el("div","","riassunto"); riassunto.setAttribute("aria-live","polite");
  const caldaia = riga("🔥 Caldaia", z.chiama || !(z.rele.length+z.testine.length));
  righe.push({nome:"la caldaia", spunta:caldaia});
  // se non si e ancora detto qual e il rele della caldaia, lo si sceglie qui
  let quale = null, campoQuale = null;
  const dellaCaldaia = new Set(t.caldaia.map(r=>r.id+"|"+r.dp));
  if(!t.caldaia.length){
    quale = scelte([["","Scegli il relè..."], ...releDisponibili()]);
    campoQuale = el("div","","modulo"); campoQuale.append(campo("Quale relè accende la caldaia?",quale)); c.append(campoQuale);
  }
  const rele = releDisponibili().filter(v=>!dellaCaldaia.has(v[0]));
  for(const r of z.rele){const k = r.id+"|"+r.dp; if(!rele.some(v=>v[0]===k)) rele.push([k,"Relè non raggiungibile"])}
  const sRele = rele.map(([k,nome])=>{
    const gia = z.rele.find(r=>r.id+"|"+r.dp===k), s = riga(nome, !!gia);
    righe.push({nome:nome, spunta:s}); return {k:k, gia:gia, s:s};
  });
  const sTeste = dati.dispositivi.filter(d=>d.testina || z.testine.includes(d.id)).map(d=>{
    const s = riga("Valvola "+d.nome, z.testine.includes(d.id)), altra = testinaPresa(d.id, z.id);
    if(altra && !s.checked){ s.disabled = true; s.parentElement.append(el("small","già in «"+altra+"»","muto")) }
    righe.push({nome:"la valvola "+d.nome, spunta:s}); return {id:d.id, s:s};
  });
  const scrivi = () => {
    const si = righe.filter(r=>r.spunta.checked).map(r=>r.nome);
    riassunto.textContent = si.length ? "Sotto i "+gradi(z.obiettivo)+" accendo: "+si.join(", ")+". Arrivati a "+gradi(z.obiettivo)+" spengo." : "Non accendo nulla: vedi solo la temperatura.";
    if(campoQuale) campoQuale.hidden = !caldaia.checked;
    if(quale) for(const x of sRele) x.s.parentElement.hidden = caldaia.checked && quale.value===x.k;     // non due volte lo stesso
  };
  c.onchange = scrivi; scrivi(); c.append(riassunto);
  if(!z.libera) c.append(bottone("Altre impostazioni (nome, sensore, elimina)","",()=>{$("#avviso").close("no"); apriZona(z)}));
  if(!await finestrella({titolo:z.nome, ok:"Salva", extra:c,
      testo:(z.temp===null?"":"Adesso ci sono "+gradi(z.temp)+". ")+"Cosa deve accendere quando fa freddo?"})) return;
  if(quale && caldaia.checked && quale.value){
    const [id,dp] = quale.value.split("|");
    if(!await mandaTermostato("/api/termostato/generale",{attivo:t.attivo, caldaia:[{id:id, dp:dp, quando:"freddo", tipo:"rele"}]})) return;
  }
  await mandaTermostato("/api/termostato/zona",{id:z.libera?"":z.id, nome:z.nome, sensore:z.sensore, centrale:!!z.centrale, chiama:caldaia.checked,
    rele:sRele.filter(x=>x.s.checked && x.k!==(quale&&caldaia.checked?quale.value:null)).map(x=>{const [id,dp] = x.k.split("|"); return {id:id, dp:dp, quando:x.gia?x.gia.quando:"freddo", tipo:x.gia?x.gia.tipo:"rele"}}),
    testine:sTeste.filter(x=>x.s.checked).map(x=>x.id)});
}

// tutto quello che riguarda l'antigelo, aperto toccando il suo tasto
async function finestraGelo(cambia){
  const t = dati.termostato, e = t.esterno, c = el("div","","modulo"), t1 = el("div","","azioni");
  if(TOCCO){        // dal monitor si accende o si spegne soltanto: il sensore si sceglie dal pannello
    if(!t.antigelo && !e.id){avvisa("Antigelo","Prima serve il sensore esterno: si associa dal telefono o dal computer."); return}
    if(await finestrella({titolo:"Antigelo", ok:t.antigelo?"Spegni antigelo":"Accendi antigelo", annulla:"Chiudi",
        testo:(t.antigelo?"È inserito":"È spento")+": sotto i 7° all'esterno, o in una stanza, accende la caldaia anche a termostato spento."}))
      cambia({antigelo:!t.antigelo})();
    return;
  }
  let poi = "";
  const chiudi = che => () => {poi = che; $("#avviso").close("no")};
  c.append(el("div", !e.id ? "Nessun sensore esterno associato." : "Sensore esterno: "+e.nome+(e.buono?" · "+gradi(e.temp):" · non risponde"), "stato-d "+(!e.id||!e.buono?"ko":e.attivo?"allerta":"no")));
  t1.append(bottone(e.id?"Cambia sensore":"Associa sensore","",chiudi("cambia")));
  if(e.id) t1.append(bottone("Togli sensore","",chiudi("togli")));
  c.append(t1);
  const si = await finestrella({titolo:"Antigelo", ok:t.antigelo?"Spegni antigelo":"Accendi antigelo", annulla:"Chiudi", extra:c,
    testo:(t.antigelo?"È inserito":"È spento")+": sotto i 7° all'esterno, o in una stanza, accende la caldaia anche a termostato spento."});
  if(poi==="cambia" || (si && !t.antigelo && !e.id)) return scegliEsterno(cambia);
  if(poi==="togli"){
    if(await finestrella({titolo:"Togli il sensore", ok:"Togli",
        testo:"Tolgo «"+e.nome+"» dall'antigelo? L'antigelo si spegne; per riaccenderlo dovrai scegliere di nuovo un sensore."}))
      cambia({gelo_sensore:""})();
    return;
  }
  if(si) cambia({antigelo:!t.antigelo})();
}

// il sensore esterno dell'antigelo: si sceglie da una finestra
async function scegliEsterno(cambia){
  const t = dati.termostato;
  const sensori = dati.dispositivi.filter(d=>d.misure.some(m=>m.startsWith("Temperatura"))).map(d=>[d.id,d.nome]);
  if(!sensori.length){avvisa("Associa un sensore di temperatura","Non vedo ancora nessun sensore. Aggiungine uno dalla Dashboard e riprova."); return}
  const scelta = scelte([["","Scegli il sensore..."], ...sensori]), c = el("div","","modulo");
  c.append(campo("Sensore esterno",scelta));
  scelta.value = t.esterno.id;
  if(!await finestrella({titolo:"Associa un sensore di temperatura", ok:"Associa", extra:c,
      testo:"Per l'antigelo serve un sensore di temperatura esterno: sotto i 7° accende la caldaia."})) return;
  if(!scelta.value){avvisa("Antigelo","Nessun sensore scelto: l'antigelo non è cambiato."); return}
  cambia({gelo_sensore:scelta.value, antigelo:true})();
}
// rele della caldaia e ritardo di accensione
const RITARDI = [["Secondi",[0,5,10,15,30,45]], ["Minuti",[60,120,180,240,300,600,900]]];
const nomeRitardo = v => !v ? "Subito" : v<60 || v%60 ? v+" s" : (v/60)+" min";
const durataRitardo = v => v<60 || v%60 ? v+" secondi" : v===60 ? "1 minuto" : (v/60)+" minuti";
function riquadroCaldaia(){
  const salvato = dati.termostato.ritardo;
  let scelto = salvato;
  const r = el("div","","riquadro"), griglia = el("div","","cal-griglia"), caldaia = sceltaRele(dati.termostato.caldaia, false);
  const a = el("div","","cal-blocco"), b = el("div","","cal-blocco"), frase = el("div","","muto cal-frase"), avviso = el("span","Premi Salva per confermare.","muto");
  a.append(el("h4","Relè"), caldaia, el("div","Si chiude quando almeno una stanza chiede caldo. Deve essere a contatto pulito.","muto"));
  b.append(el("h4","Ritardo di accensione"));
  const segna = () => {
    for(const t of b.querySelectorAll("[data-s]")){const si = +t.dataset.s===scelto; t.classList.toggle("giallo",si); t.setAttribute("aria-pressed",si)}
    frase.textContent = !scelto ? "Il relè scatta appena una stanza chiede caldo."
      : "Nelle stanze con valvole o testine il relè aspetta "+durataRitardo(scelto)+", così fanno in tempo ad aprirsi. Senza valvole scatta subito.";
    avviso.hidden = scelto===salvato;
  };
  for(const [nome,valori] of RITARDI){
    const riga = el("div","","cal-tempi"), tutti = [...valori];
    if(nome==="Minuti" && !RITARDI.some(x=>x[1].includes(salvato))) tutti.push(salvato);
    for(const v of tutti.sort((x,y)=>x-y)){const t = bottone(nomeRitardo(v),"",()=>{scelto = v; segna()}); t.dataset.s = v; riga.append(t)}
    b.append(el("small",nome,"cal-gruppo"), riga);
  }
  b.append(frase);
  griglia.append(a,b);
  const piede = el("div","","azioni");
  piede.append(bottone("Salva caldaia","giallo",async()=>{
    if(await mandaTermostato("/api/termostato/generale",{attivo:dati.termostato.attivo, caldaia:caldaia.leggi(), ritardo:scelto})){
      avviso.hidden = true; avvisa("Termostato","Impostazioni della caldaia salvate.");
    }
  }), avviso);
  r.id = "caldaia-r"; r.append(el("h3","🔥 Caldaia"), griglia, piede);
  segna();
  return r;
}
function paginaTermostato(){
  zonaAperta = orariDi = null;
  const testa = el("div"); testa.id = "generale";
  const zone = el("div"); zone.id = "zone";
  const editor = el("div"); editor.id = "editor";
  const impianto = riquadroCaldaia(); impianto.classList.add("impianto");
  // le stanze stanno in una finestra: sul monitor, se sono tante, se ne vede una riga e si scorre in su
  const riquadro = el("div"), finestra = el("div"); riquadro.id = "zone-riquadro"; finestra.id = "zone-finestra";
  finestra.append(zone); riquadro.append(finestra);
  $("#vista").append(testa, barraStanze(), riquadro, editor, impianto);
  elencoZone();
}

// sopra le stanze: aggiungi, rimuovi e quante schede per riga (il monitor lo sceglie in Aspetto)
function barraStanze(){
  const b = el("div"); b.id = "barra-stanze";
  const nuova = bottone("+ Aggiungi stanza","giallo",()=>apriZona(null)); nuova.id = "aggiungi-stanza";
  const via = bottone("− Rimuovi stanza","rosso",rimuoviStanza); via.id = "rimuovi-stanza"; via.hidden = true;
  const righe = el("div","","per-riga");
  righe.append(el("span","Schede per riga","muto"), sceltaColonne(document.documentElement.dataset.colonne || "4", v=>{
    const d = document.documentElement.dataset; d.colonne = v;
    // dentro il pannello aperto dal monitor vale la scelta del monitor
    if("temaPannello" in d){d.colonneMonitor = v; invia("/api/schermo/colonne",{colonne:v}).catch(()=>{})} else salvaAspetto("colonne",v);
  }));
  b.append(nuova, via, righe);
  return b;
}
function sceltaColonne(attuale, scelto){
  const s = el("div","","seg");
  for(const v of ["3","4"]){
    const b = el("button",v,v===attuale?"si":""); b.type = "button"; b.dataset.colonne = v; b.setAttribute("aria-pressed", v===attuale);
    b.onclick = () => {for(const x of s.children){x.classList.toggle("si",x===b); x.setAttribute("aria-pressed",x===b)} scelto(v)};
    s.append(b);
  }
  return s;
}
async function rimuoviStanza(){
  const t = dati.termostato, c = el("div","","associa-lista");
  const righe = [...t.zone, ...(t.centralizzato ? [] : t.liberi)].map(z=>{
    const l = el("label","","scelta-d"), s = el("input"); s.type = "radio"; s.name = "via-stanza"; s.value = z.id;
    l.append(s, el("span",z.nome)); if(z.libera) l.append(el("small","solo sensore","muto"));
    c.append(l); return s;
  });
  if(!await finestrella({titolo:"Rimuovi stanza", pericolo:true, ok:"Rimuovi", extra:c,
      testo:"Quale vuoi togliere dal termostato? Sensore, relè e valvole restano: per rimetterla usa «+ Aggiungi stanza»."})) return;
  const s = righe.find(x=>x.checked);
  if(!s){avvisa("Rimuovi stanza","Non hai scelto nessuna stanza: non è cambiato niente."); return}
  chiudiOrari();
  await comandaZona(s.value,{comando:"elimina"})();
}

// ------- sul monitor: tante stanze si sfogliano in verticale, una riga per volta
const sfoglia = {ora:0, quante:1, passi:[0], mossa:false};
function impagina(){
  const l = $("#zone"), f = $("#zone-finestra"); if(!l || !f || sfoglia.mossa) return;
  const n = +document.documentElement.dataset.colonne || 4, carte = [...l.querySelectorAll(":scope > .zona")];
  l.classList.toggle("tante", carte.length>n);
  if(!TOCCO) return;
  const riquadro = $("#zone-riquadro"), dial = carte.map(c=>c.querySelector(".manopola")).filter(Boolean);
  let tacche = riquadro.querySelector(".tacche"), altre = riquadro.querySelector(".altre-stanze");
  if(!tacche){
    tacche = el("div","","tacche"); altre = el("button","","altre-stanze"); altre.type = "button";
    altre.onclick = () => vaiStanze(sfoglia.ora<sfoglia.quante-1 ? sfoglia.ora+1 : 0, true);
    riquadro.append(tacche, altre);
  }
  tacche.hidden = altre.hidden = true;
  f.classList.remove("pagine"); f.style.height = l.style.transform = l.style.transition = "";
  for(const c of carte) c.style.minHeight = "";
  for(const d of dial) d.style.maxWidth = "";
  l.classList.remove("stretta");
  sfoglia.quante = 1; sfoglia.passi = [0];
  if(carte.length<=n || !l.offsetHeight){if(carte.length<=n) sfoglia.ora = 0; return}
  // si sfoglia solo se le righe hanno proprio n schede e una riga intera sta nello schermo
  if(carte[n-1].offsetTop!==carte[0].offsetTop || carte[n].offsetTop===carte[0].offsetTop) return;
  let cima = 0; for(let e=f; e; e=e.offsetParent) cima += e.offsetTop;
  const scala = parseFloat(document.documentElement.style.zoom) || 1, barra = $("#barra-tocco");
  const libero = innerHeight/scala - cima - (barra && !barra.hidden ? barra.offsetHeight : 0) - 34;
  const misura = () => Math.max(...carte.map(c=>c.offsetHeight));
  let alta = misura();
  // un avviso allunga le schede: via le righe di contorno e, se non basta, si stringe la manopola
  if(alta>libero){l.classList.add("stretta"); alta = misura()}
  if(alta>libero && dial.length){
    const larga = Math.max(180, Math.max(...dial.map(d=>d.offsetWidth)) - Math.ceil((alta-libero)*1.15));
    for(const d of dial) d.style.maxWidth = larga+"px";
    alta = misura();
  }
  if(alta>libero+2){for(const d of dial) d.style.maxWidth = ""; l.classList.remove("stretta"); return}      // non ci sta: si scorre come sempre
  for(const c of carte) c.style.minHeight = alta+"px";
  f.classList.add("pagine"); f.style.height = alta+"px";
  sfoglia.quante = Math.ceil(carte.length/n);
  sfoglia.passi = Array.from({length:sfoglia.quante}, (_,p)=>carte[p*n].offsetTop - carte[0].offsetTop);
  sfoglia.ora = Math.min(sfoglia.ora, sfoglia.quante-1);
  if(tacche.childElementCount!==sfoglia.quante){tacche.replaceChildren(); for(let p=0;p<sfoglia.quante;p++) tacche.append(el("i"))}
  tacche.hidden = altre.hidden = false;
  vaiStanze(sfoglia.ora);
}
function vaiStanze(p, piano){
  const l = $("#zone"), riquadro = $("#zone-riquadro"); if(!l || !riquadro) return;
  sfoglia.ora = Math.max(0, Math.min(p, sfoglia.quante-1));
  l.style.transition = piano ? "transform .25s cubic-bezier(.2,.7,.3,1)" : "none";
  l.style.transform = "translate3d(0,"+(-sfoglia.passi[sfoglia.ora])+"px,0)";
  const n = +document.documentElement.dataset.colonne || 4, carte = [...l.querySelectorAll(":scope > .zona")];
  riquadro.querySelectorAll(".tacche i").forEach((x,i)=>x.classList.toggle("on", i===sfoglia.ora));
  const altre = riquadro.querySelector(".altre-stanze"); if(!altre) return;
  const avanti = sfoglia.ora<sfoglia.quante-1;
  const nomi = avanti ? carte.slice((sfoglia.ora+1)*n) : carte.slice(0, sfoglia.ora*n);
  altre.textContent = (avanti ? "⌃  Scorri in su: " : "⌄  Scorri in giù: ") + nomi.map(c=>c.dataset.nome + (c.dataset.fiamma ? " 🔥" : "")).join(", ");
}
// mentre il dito trascina: d = spostamento in punti della pagina, frenato oltre la prima e l'ultima riga
function tiraStanze(d){
  const l = $("#zone"); if(!l) return;
  if((sfoglia.ora===0 && d>0) || (sfoglia.ora===sfoglia.quante-1 && d<0)) d *= .25;
  l.style.transition = "none"; l.style.transform = "translate3d(0,"+(d-sfoglia.passi[sfoglia.ora])+"px,0)";
}
addEventListener("resize", ()=>setTimeout(impagina,50));

const minuti = t => {const [h,m] = t.split(":").map(Number); return h*60+m};
// sul monitor non c'e la tastiera: l'ora si sceglie toccandola in una griglia
async function sceltaOra(casella, titolo){
  const due = n => String(n).padStart(2,"0");
  let [h,m] = (casella.value || "12:00").split(":");
  const box = el("div","","scelta-ora"), vista = el("div","","ora-scelta"), ore = el("div","","ore-tocco"), min = el("div","","min-tocco");
  const segna = () => {vista.textContent = h+":"+m; for(const b of box.querySelectorAll("button")) b.classList.toggle("on", b.dataset.h===h || b.dataset.m===m)};
  for(let i=0;i<24;i++){const b = el("button",due(i),"gg"); b.type = "button"; b.dataset.h = due(i); b.onclick = () => {h = b.dataset.h; segna()}; ore.append(b)}
  for(let i=0;i<60;i+=5){const b = el("button",":"+due(i),"gg"); b.type = "button"; b.dataset.m = due(i); b.onclick = () => {m = b.dataset.m; segna()}; min.append(b)}
  box.append(vista, el("small","Ora"), ore, el("small","Minuti"), min); segna();
  if(await finestrella({titolo:titolo, testo:"", ok:"Conferma", extra:box})){casella.value = h+":"+m; casella.dispatchEvent(new Event("input",{bubbles:true}))}
}
// un campo dei gradi: con la tastiera e una casella, sul monitor ha i tasti meno e piu
function campoGradi(testo, casella){
  if(!TOCCO) return campo(testo, casella);
  casella.readOnly = true;
  const tasto = (segno, passo) => {const b = el("button",segno,"gg"); b.type = "button"; b.setAttribute("aria-label",(passo<0?"Meno ":"Più ")+testo);
    b.onclick = () => {const v = parseFloat(casella.value); casella.value = Math.min(30,Math.max(5,Math.round(((isNaN(v)?20:v)+passo)*10)/10)); casella.dispatchEvent(new Event("input",{bubbles:true}))}; return b};
  const d = el("div","","passi"), riga = el("div"); riga.append(tasto("−",-0.5), casella, tasto("+",0.5)); d.append(el("small",testo), riga);
  return d;
}
function campoOra(testo, casella){
  if(TOCCO){const v = casella.value; casella.type = "text"; casella.value = v; casella.readOnly = true; casella.classList.add("ora-tocco"); casella.onclick = () => sceltaOra(casella, testo)}
  return campo(testo, casella);
}
// cronotermostato: per ogni fascia si toccano i giorni, poi dalle, alle e gradi
function editorFasce(iniziali, baseIniziale){
  const tutto = el("div","","crono"), righe = el("div"), settimana = el("div","","settimana");
  const numero = v => {const i = el("input"); i.type = "number"; i.step = "0.1"; i.min = 5; i.max = 30; i.value = v; return i};
  const base = numero(baseIniziale===undefined?17:baseIniziale);
  const leggiRiga = x => ({giorni:x.tasti.map((b,i)=>b.classList.contains("on")?i:-1).filter(i=>i>=0), dalle:x.dalle.value, alle:x.alle.value, temp:parseFloat(x.temp.value)});
  const disegna = () => {
    const resto = parseFloat(base.value);
    for(const x of righe.children){
      const f = leggiRiga(x);
      x.spiega.textContent = !f.giorni.length ? "Scegli almeno un giorno." : !f.dalle || !f.alle || isNaN(f.temp) ? "" :
        "Alle "+f.dalle+" passa a "+gradi(f.temp)+", alle "+f.alle+(minuti(f.alle)<=minuti(f.dalle)?" del giorno dopo":"")+" finisce"
        +(isNaN(resto)?".":" (resto del tempo "+gradi(resto)+").");
    }
    const fasce = [...righe.children].map(leggiRiga).filter(f=>f.dalle && f.alle && !isNaN(f.temp));
    settimana.replaceChildren(...GIORNI.map((g,k)=>{
      const pezzi = [];
      for(const f of fasce){
        const a = minuti(f.dalle), b = minuti(f.alle), notte = b<=a;
        if(f.giorni.includes(k)) pezzi.push([a, notte?1440:b, f.temp, a]);
        if(notte && f.giorni.includes((k+6)%7) && b>0) pezzi.push([0, b, f.temp, a-1440]);   // la coda della sera prima
      }
      pezzi.sort((x,y)=>x[3]-y[3] || x[2]-y[2]);      // quella iniziata per ultima sta sopra: e quella che vale
      const riga = el("div","","gg-riga"), barra = el("div","","gg-barra");
      barra.setAttribute("role","img");
      barra.setAttribute("aria-label", g+": "+(pezzi.length?pezzi.map(p=>"da minuto "+p[0]+" a "+p[1]+" "+gradi(p[2])).join(", "):"solo temperatura di base"));
      for(const [a,b,t] of pezzi){
        const s = el("i"); s.style.left = a/14.4+"%"; s.style.width = (b-a)/14.4+"%"; s.style.background = tinta(t); s.title = gradi(t);
        barra.append(s);
      }
      riga.append(el("span",g), barra); return riga;
    }), Object.assign(el("div","","gg-ore"),{innerHTML:"<span>0</span><span>6</span><span>12</span><span>18</span><span>24</span>"}));
  };
  const fascia = v => {
    const x = el("div","","rigafascia"), giorni = el("div","","gg-giorni"), rapidi = el("div","","gg-giorni rapidi"), campi = el("div","","modulo gg-campi");
    const metti = (b,si) => {b.classList.toggle("on",si); b.setAttribute("aria-pressed",si)};
    x.tasti = GIORNI.map((g,i)=>{
      const b = el("button",g,"gg"); b.type = "button"; metti(b, v.giorni.includes(i));
      b.onclick = () => {metti(b, !b.classList.contains("on")); disegna()};
      giorni.append(b); return b;
    });
    for(const [nome,quali] of [["Tutti",[0,1,2,3,4,5,6]],["Lun-Ven",[0,1,2,3,4]],["Sab-Dom",[5,6]]]){
      const b = el("button",nome,"gg"); b.type = "button";
      b.onclick = () => {x.tasti.forEach((t,i)=>metti(t,quali.includes(i))); disegna()};
      rapidi.append(b);
    }
    x.dalle = el("input"); x.dalle.type = "time"; x.dalle.value = v.dalle;
    x.alle = el("input"); x.alle.type = "time"; x.alle.value = v.alle;
    x.temp = numero(v.temp);
    const via = bottone("✕","rosso",()=>{x.remove(); disegna()}); via.setAttribute("aria-label","Togli questa fascia");
    campi.append(campoOra("Dalle",x.dalle), campoOra("Alle",x.alle), campoGradi("Gradi",x.temp), via);
    x.spiega = el("div","","muto spiega");
    x.append(giorni, rapidi, campi, x.spiega); x.oninput = disegna;
    righe.append(x);
  };
  iniziali.forEach(fascia);
  base.oninput = () => disegna();
  const resto = el("div","","modulo"); resto.append(campoGradi("Resto del tempo (gradi)",base));
  tutto.append(righe, bottone("+ Aggiungi fascia","",()=>{fascia({giorni:[0,1,2,3,4],dalle:"12:00",alle:"14:00",temp:20}); disegna()}), resto,
    el("div","Accende all'ora di «Dalle» e finisce all'ora di «Alle». Se due fasce si sovrappongono vale quella che inizia dopo. 22:00-06:00 continua il giorno dopo.","muto"), settimana);
  disegna();
  tutto.leggi = () => {
    const fasce = [...righe.children].map(leggiRiga), b = parseFloat(base.value);
    return isNaN(b) || fasce.some(f=>!f.giorni.length || !f.dalle || !f.alle || isNaN(f.temp)) ? null : {fasce, base:b};
  };
  return tutto;
}
// Fasce accavallate: le stesse ore di prima, riscritte senza sovrapposizioni (vale chi inizia dopo).
function senzaSovrapposizioni(fasce){
  const SETTIMANA = 10080, pezzi = [];
  for(const f of fasce) for(const g of f.giorni){
    const a = g*1440+minuti(f.dalle);
    let lungo = minuti(f.alle)-minuti(f.dalle); if(lungo<=0) lungo += 1440;
    pezzi.push({a, lungo, temp:f.temp});
  }
  const tagli = [...new Set(pezzi.flatMap(p=>[p.a%SETTIMANA, (p.a+p.lungo)%SETTIMANA]))].sort((x,y)=>x-y);
  let sovrapposte = false;
  const tratti = [];
  tagli.forEach((da,i)=>{
    const fino = i+1<tagli.length ? tagli[i+1] : tagli[0]+SETTIMANA;
    const sopra = pezzi.filter(p=>(da-p.a+SETTIMANA)%SETTIMANA < p.lungo);
    if(!sopra.length) return;
    if(sopra.length>1) sovrapposte = true;
    const eta = p => (da-p.a+SETTIMANA)%SETTIMANA;          // da quanto e iniziata
    const vince = sopra.sort((x,y)=>eta(x)-eta(y) || y.temp-x.temp)[0];
    const ultimo = tratti[tratti.length-1];
    if(ultimo && ultimo.vince===vince && ultimo.fino===da) ultimo.fino = fino;
    else tratti.push({da, fino, vince});
  });
  // lo stesso tratto puo essere a cavallo fra domenica e lunedi
  const primo = tratti[0], coda = tratti[tratti.length-1];
  if(tratti.length>1 && primo.vince===coda.vince && coda.fino%SETTIMANA===primo.da){coda.fino += primo.fino-primo.da; tratti.shift()}
  const testo = m => String(Math.floor(m%1440/60)).padStart(2,"0")+":"+String(m%60).padStart(2,"0");
  const uguali = new Map();
  for(const t of tratti){
    const chiave = testo(t.da)+"|"+testo(t.fino)+"|"+t.vince.temp;
    if(!uguali.has(chiave)) uguali.set(chiave, {giorni:new Set(), dalle:testo(t.da), alle:testo(t.fino), temp:t.vince.temp});
    uguali.get(chiave).giorni.add(Math.floor(t.da/1440)%7);
  }
  return {sovrapposte, fasce:[...uguali.values()].map(f=>({...f, giorni:[...f.giorni].sort()}))
    .sort((x,y)=>x.giorni[0]-y.giorni[0] || minuti(x.dalle)-minuti(y.dalle))};
}
// prima di salvare: se si accavallano chiede se aggiustare; false = l'utente vuole correggere da se
async function controllaSovrapposte(letto){
  const nuovo = senzaSovrapposizioni(letto.fasce);
  if(!nuovo.sovrapposte) return true;
  const elenco = el("div","","anteprima-fasce");
  for(const f of nuovo.fasce)
    elenco.append(el("div",(f.giorni.length===7?"Tutti i giorni":f.giorni.map(g=>GIORNI[g]).join(" "))+" · "+f.dalle+" - "+f.alle+" · "+gradi(f.temp)));
  if(!await finestrella({titolo:"Orari sovrapposti", ok:"Aggiusta e salva", annulla:"Correggo io", extra:elenco,
      testo:"Due o più fasce coprono le stesse ore. Posso aggiustarle così, facendo valere quella che inizia dopo:"})) return false;
  letto.fasce = nuovo.fasce;
  return true;
}
// la finestra degli orari: contiene solo le fasce, per Casa o per una stanza
let orariDi = null;      // di chi e la finestra degli orari aperta: "casa" o l'id di una stanza
// gli orari si vedono solo in Programma: passando ad altro la finestra si chiude
function chiudiOrari(chi){
  if(orariDi===null || (chi!==undefined && chi!==orariDi)) return;
  orariDi = zonaAperta = null; $("#editor").replaceChildren();
}
function apriOrari(chi, titolo, spiegazione, indirizzo, programma){
  const e = $("#editor"), f = el("div","","riquadro"), orari = editorFasce(programma.fasce, programma.base);
  zonaAperta = orariDi = chi;
  const chiudi = () => chiudiOrari(), t = el("div","","azioni");
  t.append(bottone("Salva orari","giallo",async()=>{
    const letto = orari.leggi();
    if(!letto){avvisa("Non salvati","Per ogni fascia scegli almeno un giorno e compila orari e gradi."); return}
    if(!await controllaSovrapposte(letto)) return;
    if(await mandaTermostato(indirizzo, letto)) chiudi();
  }), bottone("Annulla","",chiudi));
  const cima = el("div","","titolo-orari");
  cima.append(el("h3",titolo), bottone("❐ Copia su altre stanze","",()=>copiaOrari(chi, orari, indirizzo)));
  f.append(cima, el("div",spiegazione,"muto"), orari, t);
  e.replaceChildren(f); f.scrollIntoView({behavior:"smooth"});
}
async function copiaOrari(chi, orari, indirizzo){
  const letto = orari.leggi();
  if(!letto){avvisa("Non copiati","Per ogni fascia scegli almeno un giorno e compila orari e gradi."); return}
  const t = dati.termostato, altre = [...t.zone, ...t.liberi].filter(z=>z.id!==chi);
  if(!altre.length){avvisa("Copia orari","Non ci sono altre stanze su cui copiare."); return}
  if(!await controllaSovrapposte(letto)) return;
  const c = el("div","","associa-lista");
  const riga = testo => {const l = el("label","","scelta-d"), s = el("input"); s.type = "checkbox"; l.append(s, el("span",testo)); c.append(l); return s};
  const tutte = riga("Tutte"), spunte = altre.map(z=>[z.id, riga(z.nome)]);
  c.onchange = e => {if(e.target===tutte) for(const [,s] of spunte) s.checked = tutte.checked; else tutte.checked = spunte.every(([,s])=>s.checked)};
  if(!await finestrella({titolo:"Copia su altre stanze", ok:"Copia", extra:c,
      testo:"Gli orari che vedi vengono salvati qui e copiati nelle stanze scelte, al posto dei loro. Passano in Programma."})) return;
  const stanze = spunte.filter(([,s])=>s.checked).map(([id])=>id);
  if(!stanze.length){avvisa("Copia orari","Nessuna stanza scelta: non ho copiato nulla."); return}
  if(await mandaTermostato(indirizzo, letto) && await mandaTermostato("/api/termostato/copia", Object.assign({stanze:stanze}, letto))){
    chiudiOrari(); avvisa("Orari copiati","Copiati in "+stanze.length+(stanze.length===1?" stanza.":" stanze."));
  }
}
const apriOrariCasa = () => apriOrari("casa","Orari di Casa","Valgono per tutte le stanze.","/api/termostato/casa",dati.termostato.casa);
const apriOrariZona = z => apriOrari(z.id,"Orari "+z.nome,"Valgono solo per questa stanza.","/api/termostato/zona/"+z.id+"/orari",z);

function apriZona(z, proposto){
  const sensori = dati.dispositivi.filter(d=>d.misure.some(m=>m.startsWith("Temperatura"))).map(d=>[d.id,d.nome]);
  const e = $("#editor"); e.replaceChildren(); orariDi = null;
  if(!z && !sensori.length){avvisa("Termostato","Non vedo ancora nessun sensore di temperatura. Riprova tra qualche secondo."); return}
  zonaAperta = z ? z.id : "";
  const f = el("div","","riquadro"), nome = el("input"); nome.maxLength = 40; nome.placeholder = "Es. Camera matrimoniale";
  if(z && !sensori.some(s=>s[0]===z.sensore)) sensori.push([z.sensore, z.nome_sensore]);
  const sensore = scelte(sensori), centrale = scelte([["0","No"],["1","Sì"]]), chiama = scelte([["1","Sì"],["0","No"]]);
  chiama.value = !z || z.chiama || !(z.rele.length+z.testine.length) ? "1" : "0";
  nome.value = z ? z.nome : "";
  if(z){sensore.value = z.sensore; centrale.value = z.centrale?"1":"0"}
  else if(proposto){sensore.value = proposto.id; nome.value = proposto.nome.slice(0,40); e.scrollIntoView({block:"nearest"})}
  const g = el("div","","modulo");
  g.append(campo("Nome della stanza",nome), campo("Sensore",sensore), campo("Sensore di riferimento della casa",centrale), campo("Accende la caldaia",chiama));
  const rele = sceltaRele(z ? z.rele : [], true);
  const testine = el("div","","spunte"), scelte_t = dati.dispositivi.filter(d=>d.testina || (z && z.testine.includes(d.id)));
  for(const d of scelte_t){
    const l = el("label"), c = el("input"); c.type = "checkbox"; c.value = d.id; c.checked = !!z && z.testine.includes(d.id);
    l.append(c, el("span",d.nome)); testine.append(l);
    const altra = testinaPresa(d.id, z ? z.id : "");
    if(altra && !c.checked){ c.disabled = true; l.append(el("small","già in «"+altra+"»","muto")) }
  }
  if(!scelte_t.length) testine.append(el("div","Nessuna testina trovata. Aggiungila dalla Dashboard con «Aggiungi Zigbee», poi premi Sincronizza.","muto"));
  const chiudi = () => {zonaAperta = null; e.replaceChildren()};
  const salva = bottone("Salva stanza","giallo",async()=>{
    if(await mandaTermostato("/api/termostato/zona",{id:zonaAperta||"", nome:nome.value, sensore:sensore.value, centrale:centrale.value==="1", chiama:chiama.value==="1",
        rele:rele.leggi(),
        testine:[...testine.querySelectorAll("input:checked")].map(c=>c.value)})) chiudi();
  });
  const t = el("div","","azioni"); t.append(salva, bottone("Annulla","",chiudi));
  if(z) t.append(bottone("Rimuovi stanza","rosso",async()=>{
    if(await finestrella({titolo:"Rimuovi stanza", pericolo:true, ok:"Rimuovi",
        testo:z.nome+" non sarà più regolata dal termostato. Il sensore, i relè e la stanza dell'app restano dove sono."})){ comandaZona(z.id,{comando:"elimina"})(); chiudi(); }
  }));
  f.append(el("h3", z ? "Impostazioni "+z.nome : "Nuova stanza"), g,
    el("h3","Valvole e fan coil (con relè)"), rele,
    el("h3","Testine termostatiche Zigbee"), testine,
    ...(z ? [] : [el("div","La stanza nasce con il programma standard: lo cambi con il tasto Orari, in Per stanza.","muto")]), t);
  e.append(f); f.scrollIntoView({behavior:"smooth"});
}

const daMandare = {};       // id stanza -> timer: temperatura scelta ma non ancora inviata
let dito = false;           // si sta trascinando la manopola
const SVG = (tipo, attr) => {const e = document.createElementNS("http://www.w3.org/2000/svg",tipo); for(const k in attr) e.setAttribute(k,attr[k]); return e};
const giro = t => 135 + (Math.min(30,Math.max(5,t))-5)/25*270;     // 5..30 gradi su tre quarti di cerchio
const punto = a => [150+120*Math.cos(a*Math.PI/180), 150+120*Math.sin(a*Math.PI/180)];
const arco = (da, a) => "M "+punto(da)+" A 120 120 0 "+(a-da>180?1:0)+" 1 "+punto(a);
const tinta = t => "hsl("+Math.round(210 - (Math.min(24,Math.max(15,t))-15)/9*190)+" 85% 50%)";   // dal blu all'arancio

// ------- stili del termostato (Impostazioni → Aspetto): cambia solo il disegno, i comandi sono quelli di sempre
const STILI_TERMO = [["attuale","Attuale"],["iride","Iride del rapace"],["sfera","Sfera liquida"],["colonna","Colonna di calore"],
  ["cifra","Cifra gigante"],["giornata","La giornata"],["righello","Righello"],["quadrante","Quadrante"],["minimal","Minimal"]];
const stileTermo = () => {const d = document.documentElement.dataset, s = d.termo; return !("termoFermo" in d) && STILI_TERMO.some(x=>x[0]===s) ? s : "attuale"};
const classeTermo = () => stileTermo()==="attuale" ? "" : " st st-"+stileTermo();
let nDisegno = 0;                       // ogni disegno ha le sue sfumature: i nomi non si devono ripetere

const caldo = z => !!(z.fiamma || z.scalda);
const oraScritta = z => z.temp===null || z.temp===undefined ? "ora --" : "ora "+gradi(z.temp);
const umidScritta = z => z.umidita===null || z.umidita===undefined ? "" : z.umidita.toFixed(1).replace(".",",")+"%";
const TINTE = z => caldo(z) ? ["#b83a0c","#ff8a1f","#ffe27a"] : ["#0b6e6a","#17c9a8","#b8fff0"];
function tela(alta, z){
  const s = SVG("svg",{viewBox:"0 0 300 "+alta});
  s.style.setProperty("--caldo", caldo(z) ? "#ffa63d" : "#3fe3c0");
  return s;
}
function scritta(s, x, y, testo, classe, dove){
  const e = SVG("text",{x:x, y:y, class:classe||"", "text-anchor":dove||"middle"});
  e.textContent = testo; s.append(e); return e;
}
function sfumatura(s, tipo, attr, colori){
  const id = "sf"+(++nDisegno), g = SVG(tipo, Object.assign({id:id}, attr));
  for(const [dove,colore,pieno] of colori) g.append(SVG("stop",{offset:dove, "stop-color":colore, "stop-opacity":pieno===undefined?1:pieno}));
  const d = SVG("defs",{}); d.append(g); s.append(d);
  return "url(#"+id+")";
}
function fuoco(s, z, x, y, scala){     // solo quando i relè hanno confermato, come nella manopola di sempre
  if(!z.fiamma) return;
  const f = SVG("g",{class:"fiamma",transform:"translate("+x+","+y+") scale("+scala+")",role:"img","aria-label":"Riscaldamento acceso"}), n = SVG("title",{});
  n.textContent = "Riscaldamento acceso";
  f.append(n, SVG("path",{d:"M12 0C13 6 21 9 21 18a9 9 0 0 1-18 0C3 13 6 10 8 8c0 4 2 5 3 5C9 8 10 3 12 0Z",fill:"#ff6a00"}),
    SVG("path",{d:"M12 13c1 4 5 5 5 9a5 5 0 0 1-10 0c0-4 4-5 5-9Z",fill:"#ffd21f"}));
  s.append(f);
}
const polare = (cx, cy, r, a) => [cx+r*Math.cos(a*Math.PI/180), cy+r*Math.sin(a*Math.PI/180)];
const arcoR = (cx, cy, r, da, a) => "M "+polare(cx,cy,r,da)+" A "+r+" "+r+" 0 "+(a-da>180?1:0)+" 1 "+polare(cx,cy,r,a);
function angoloDito(cx, cy, x, y){      // dal punto toccato ai gradi, sui tre quarti di cerchio
  const a = (Math.atan2(y-cy,x-cx)*180/Math.PI+360)%360;
  let q = (a-135+360)%360; if(q>270) q = q>315 ? 0 : 270;
  return 5+q/270*25;
}
// le animazioni non ripartono a ogni aggiornamento: si riprende dal punto in cui erano
const inMoto = (e, durata) => {e.style.animationDelay = "-"+((Date.now()/1000)%durata).toFixed(2)+"s"; return e};
const sulPunto = (x, y, p) => Math.hypot(x-p[0], y-p[1]) <= 34;

function disegnoClassico(z, attiva){
  const s = SVG("svg",{viewBox:"0 0 300 265"});
  const testo = (y, classe, t) => {const e = SVG("text",{x:150,y:y,class:classe,"text-anchor":"middle"}); e.textContent = t; return e};
  const fondo = SVG("path",{d:arco(135,405),class:"binario"}), pieno = SVG("path",{class:"pieno"}), pomello = SVG("circle",{r:19,class:"pomello"});
  const grande = testo(166,"voluta",""), sopra = testo(104,"piccolo",""), sotto = testo(208,"attuale",z.temp===null?"":"ora "+gradi(z.temp));
  s.append(fondo, pieno);
  if(z.temp!==null){const [x,y] = punto(giro(z.temp)); const t = SVG("circle",{cx:x,cy:y,r:6,class:"segno-ora"}); const n = SVG("title",{}); n.textContent = "Temperatura di adesso"; t.append(n); s.append(t)}
  s.append(pomello, sopra, grande, sotto);
  if(z.umidita!==null && z.umidita!==undefined) s.append(testo(241,"umido","Umidità "+z.umidita.toFixed(1).replace(".",",")+"%"));
  fuoco(s, z, 132, 46, 1.5);
  return {s:s, mostra(v){
      const a = giro(v), [x,y] = punto(a);
      pieno.setAttribute("d", a>135 ? arco(135,a) : ""); pieno.style.stroke = pomello.style.stroke = tinta(v);
      pomello.setAttribute("cx",x); pomello.setAttribute("cy",y); pomello.style.display = attiva ? "" : "none";
      sopra.textContent = "impostata"; grande.textContent = gradi(v);
    },
    presa:(x,y,v) => sulPunto(x,y,punto(giro(v))), leggi:(x,y) => angoloDito(150,150,x,y)};
}

function disegnoIride(z, attiva){
  const s = tela(322, z), [c1,c2,c3] = TINTE(z);
  const g = sfumatura(s, "linearGradient", {x1:0,y1:1,x2:1,y2:0}, [[0,c1],[.55,c2],[1,c3]]);
  s.append(SVG("circle",{cx:150,cy:150,r:146,fill:"#0a0f1c",stroke:"#38466b","stroke-width":2}),
    SVG("circle",{cx:150,cy:150,r:139,fill:"none",stroke:"#1a2440","stroke-width":6}));
  const spente = SVG("path",{stroke:"#2a3556","stroke-width":2.6,"stroke-linecap":"round",fill:"none"});
  const accese = SVG("path",{stroke:g,"stroke-width":3,"stroke-linecap":"round",fill:"none"});
  s.append(spente, accese, SVG("circle",{cx:150,cy:150,r:78,fill:"#05070d",stroke:g,"stroke-width":2.2}));
  if(z.temp!==null){
    const q = giro(z.temp), t = SVG("path",{d:"M"+polare(150,150,130,q)+" L"+polare(150,150,144,q-3.4)+" L"+polare(150,150,144,q+3.4)+" Z",fill:"#ffffff"}), n = SVG("title",{});
    n.textContent = "Temperatura di adesso"; t.append(n); s.append(t);
  }
  const pomello = SVG("circle",{r:11,class:"q-pomello"}); if(attiva) s.append(pomello);
  scritta(s,150,126,"impostata","q-m").style.fontSize = "14px";
  const grande = scritta(s,150,166,"","q-t"); grande.style.cssText = "font-size:41px;font-weight:300";
  scritta(s,150,194,oraScritta(z),"q-a").style.cssText = "font-size:15px;font-weight:800";
  if(umidScritta(z)) scritta(s,150,316,"Umidità "+umidScritta(z),"q-m").style.cssText = "font-size:15px;font-weight:700";
  fuoco(s, z, 140, 80, .85);
  return {s:s, mostra(v){
      const fin = giro(v); let si = "", no = "";
      for(let i=0;i<=90;i++){
        const a = 135+i*3, tratto = "M"+polare(150,150,86,a)+" L"+polare(150,150,[128,121,125,117,127,123][i%6],a)+" ";
        if(a<=fin+.01) si += tratto; else no += tratto;
      }
      accese.setAttribute("d", si || "M0 0"); spente.setAttribute("d", no || "M0 0");
      const [x,y] = polare(150,150,134,fin); pomello.setAttribute("cx",x); pomello.setAttribute("cy",y); pomello.style.stroke = c2;
      grande.textContent = gradi(v);
    },
    presa:(x,y,v) => sulPunto(x,y,polare(150,150,134,giro(v))), leggi:(x,y) => angoloDito(150,150,x,y)};
}

function disegnoSfera(z, attiva){
  const s = tela(312, z), [c1,c2] = caldo(z) ? ["#d9480f","#ff9a2e"] : ["#0f766e","#22d3b0"];
  const fondo = sfumatura(s, "radialGradient", {cx:.5,cy:.4,r:.65}, [[0,"#202c4a"],[1,"#0b1020"]]);
  const luce = sfumatura(s, "radialGradient", {cx:.5,cy:.5,r:.5}, [[0,"#ffffff",.34],[1,"#ffffff",0]]);
  const id = "sf"+(++nDisegno), taglio = SVG("clipPath",{id:id}); taglio.append(SVG("circle",{cx:150,cy:150,r:116}));
  s.append(taglio, SVG("path",{d:arcoR(150,150,136,135,405),fill:"none",stroke:"#2a3556","stroke-width":6,"stroke-linecap":"round"}));
  const fatto = SVG("path",{fill:"none",stroke:c2,"stroke-width":6,"stroke-linecap":"round"});
  s.append(fatto, SVG("circle",{cx:150,cy:150,r:116,fill:fondo}));
  const dentro = SVG("g",{"clip-path":"url(#"+id+")"}), acqua = SVG("g",{});
  const onda = (colore, su, sale, classe, durata) => {
    const p = SVG("path",{d:"M0 "+su+" Q75 "+(su-sale)+" 150 "+su+" T300 "+su+" T450 "+su+" T600 "+su+" T750 "+su+" T900 "+su+" V340 H0 Z",fill:colore,class:classe});
    acqua.append(inMoto(p,durata));
  };
  onda(c1,22,22,"onda1",9); onda(c2,32,-22,"onda2",5);
  dentro.append(acqua);
  for(const [x,y,r,dopo] of [[104,252,5,0],[196,258,3.5,1.4],[154,246,2.5,2.6]]){
    const b = SVG("circle",{cx:x,cy:y,r:r,fill:"#ffffff",class:"bolla"}); b.style.animationDelay = dopo+"s"; dentro.append(b);
  }
  s.append(dentro, SVG("ellipse",{cx:126,cy:82,rx:62,ry:34,fill:luce}),
    SVG("circle",{cx:150,cy:150,r:116,fill:"none",stroke:"#ffffff","stroke-opacity":.16,"stroke-width":2}));
  const pomello = SVG("circle",{r:11,class:"q-pomello"}); if(attiva) s.append(pomello);
  scritta(s,150,112,"impostata","q-ombra").style.cssText = "font-size:14px;font-weight:700";
  const grande = scritta(s,150,166,"","q-ombra"); grande.style.cssText = "font-size:58px;font-weight:800;letter-spacing:-2px";
  scritta(s,150,196,oraScritta(z),"q-ombra").style.cssText = "font-size:16px;font-weight:800";
  if(umidScritta(z)) scritta(s,150,306,"Umidità "+umidScritta(z),"q-m").style.cssText = "font-size:15px;font-weight:700";
  fuoco(s, z, 140, 56, .9);
  return {s:s, mostra(v){
      const a = giro(v), [x,y] = polare(150,150,136,a);
      acqua.setAttribute("transform","translate(0,"+(212-(v-5)/25*186).toFixed(1)+")");
      fatto.setAttribute("d", a>135 ? arcoR(150,150,136,135,a) : "M0 0");
      pomello.setAttribute("cx",x); pomello.setAttribute("cy",y); pomello.style.stroke = c2;
      grande.textContent = gradi(v);
    },
    presa:(x,y,v) => sulPunto(x,y,polare(150,150,136,giro(v))), leggi:(x,y) => angoloDito(150,150,x,y)};
}

function disegnoColonna(z, attiva){
  const s = tela(292, z), su = n => 262-(n-5)/25*232;
  s.append(SVG("rect",{x:18,y:4,width:88,height:284,rx:44,fill:"#0d1322",stroke:"#26324f"}));
  const scala = ["#2f6bff","#22b8d6","#2fd6a0","#b6dc4a","#ffc23a","#ff8a1f","#ff4d2a"], tacche = [];
  const qui = z.temp===null ? null : Math.round(Math.min(30,Math.max(6,z.temp)));
  for(let n=6;n<=30;n++){
    const r = SVG("rect",{x:n===qui?25:32, y:su(n)-3.5, width:n===qui?74:60, height:7, rx:3});
    if(n===qui){r.setAttribute("stroke","#ffffff"); r.setAttribute("stroke-width",2); const t = SVG("title",{}); t.textContent = "Temperatura di adesso"; r.append(t)}
    s.append(r); tacche.push([n,r]);
  }
  const pomello = SVG("circle",{cx:114,r:10,class:"q-pomello"}); if(attiva) s.append(pomello);
  scritta(s,138,42,"impostata","q-m","start").style.fontSize = "15px";
  const grande = scritta(s,134,100,"","q-t","start"); grande.style.cssText = "font-size:54px;font-weight:300;letter-spacing:-2px";
  const righe = [["Ora", z.temp===null?"--":gradi(z.temp)], ["Umidità", umidScritta(z)||"--"], ["Calore", z.fiamma?"acceso":z.scalda?"in attesa":"spento"]];
  righe.forEach(([nome,valore],i)=>{
    const y = 158+i*40;
    scritta(s,138,y,nome,"q-m","start").style.fontSize = "16px";
    scritta(s,294,y,valore,i===2 && caldo(z)?"q-a":"q-t","end").style.cssText = "font-size:16px;font-weight:800";
    s.append(SVG("line",{x1:138,x2:294,y1:y+14,y2:y+14,stroke:"#26324f"}));
  });
  fuoco(s, z, 266, 16, 1);
  return {s:s, mostra(v){
      for(const [n,r] of tacche) r.setAttribute("fill", n<=Math.round(v) ? scala[Math.min(6,Math.floor((n-6)/25*7))] : "#1a2238");
      pomello.setAttribute("cy",su(v)); pomello.style.stroke = scala[Math.min(6,Math.max(0,Math.floor((v-6)/25*7)))];
      grande.textContent = gradi(v);
    },
    presa:(x,y,v) => sulPunto(x,y,[114,su(v)]), leggi:(x,y) => 5+(262-y)/232*25};
}

function disegnoCifra(z, attiva){
  const s = tela(300, z), id = "sf"+(++nDisegno), taglio = SVG("clipPath",{id:id}), dentro = SVG("g",{"clip-path":"url(#"+id+")"});
  taglio.append(SVG("rect",{x:0,y:0,width:300,height:300,rx:28}));
  s.append(taglio, dentro);
  dentro.append(SVG("rect",{x:0,y:0,width:300,height:300,fill:caldo(z)?"#2a0b1c":"#04202c"}));
  const macchie = caldo(z) ? ["#e2521b","#b4235a","#c98a12"] : ["#0b7f8c","#1f4fbf","#0f8f6a"];
  [[50,40,170],[270,130,160],[60,260,140]].forEach(([x,y,r],i)=>{
    const g = sfumatura(s, "radialGradient", {cx:.5,cy:.5,r:.5}, [[0,macchie[i],.95],[.55,macchie[i],.6],[1,macchie[i],0]]);
    dentro.append(inMoto(SVG("circle",{cx:x,cy:y,r:r,fill:g,class:"macchia"+(i+1)}), [11,14,17][i]));
  });
  scritta(s,150,36,"impostata","q-b").style.cssText = "font-size:15px;font-weight:600";
  const intero = scritta(s,206,162,"","q-b","end"); intero.style.cssText = "font-size:140px;font-weight:200;letter-spacing:-8px";
  scritta(s,212,92,"°","q-b","start").style.cssText = "font-size:46px;font-weight:200";
  const decimo = scritta(s,212,160,"","q-b","start"); decimo.style.cssText = "font-size:46px;font-weight:400";
  const frase = scritta(s,150,192,"","q-b"); frase.style.fontSize = "15px";
  scritta(s,150,222,oraScritta(z)+(umidScritta(z)?"   ·   umidità "+umidScritta(z):""),"q-b").style.cssText = "font-size:15px;font-weight:700";
  s.append(SVG("line",{x1:34,x2:266,y1:264,y2:264,stroke:"#ffffff","stroke-opacity":.28,"stroke-width":6,"stroke-linecap":"round"}));
  const fatto = SVG("line",{x1:34,y1:264,y2:264,stroke:"#ffffff","stroke-width":6,"stroke-linecap":"round"});
  const pomello = SVG("circle",{cy:264,r:12,class:"q-pomello"}); s.append(fatto); if(attiva) s.append(pomello);
  fuoco(s, z, 260, 18, 1);
  const su = v => 34+(v-5)/25*232;
  return {s:s, mostra(v){
      const [a,b] = gradi(v).replace("°","").split(",");
      intero.textContent = a; decimo.textContent = ","+b;
      frase.textContent = z.temp===null ? "" : v-z.temp>.05 ? "mancano "+gradi(v-z.temp)+" per arrivarci" : "la stanza è già calda";
      fatto.setAttribute("x2",su(v)); pomello.setAttribute("cx",su(v)); pomello.style.stroke = macchie[0];
    },
    presa:(x,y,v) => Math.abs(y-264)<=30 && Math.abs(x-su(v))<=34, leggi:x => 5+(x-34)/232*25};
}

function disegnoGiornata(z, attiva){
  // col telefono di lato lo spazio e poco: resta il grafico, piu grande, senza legenda e fasce
  const corta = "app" in document.documentElement.dataset && matchMedia("(max-height:520px) and (orientation:landscape)").matches;
  const s = tela(corta ? 262 : 332, z), colore = "#ff9a2e";
  const area = sfumatura(s, "linearGradient", {x1:0,y1:0,x2:0,y2:1}, [[0,colore,.5],[1,colore,0]]);
  scritta(s,2,46,z.temp===null?"--":gradi(z.temp),"q-t","start").style.cssText = "font-size:48px;font-weight:300;letter-spacing:-2px";
  scritta(s,4,68,"adesso"+(umidScritta(z)?", umidità "+umidScritta(z):""),"q-m","start").style.fontSize = "13px";
  const grande = scritta(s,298,42,"","q-a","end"); grande.style.cssText = "font-size:34px;font-weight:800";
  scritta(s,298,66,"impostata","q-m","end").style.fontSize = "13px";
  s.append(SVG("rect",{x:0,y:80,width:300,height:178,rx:18,fill:"#131b30"}));
  const passi = z.modo==="programma" && z.giorno && z.giorno.length ? z.giorno : null;
  const adesso = new Date(), ora = adesso.getHours()*60+adesso.getMinutes();
  const punti = (z.storico||[]).filter(p=>p[0]<=ora);
  if(z.temp!==null) punti.push([ora, z.temp]);
  const tutte = [...punti.map(p=>p[1]), ...(passi ? passi.map(p=>p[1]) : []), z.obiettivo];
  const basso = Math.floor(Math.min(...tutte))-1, alto = Math.max(Math.ceil(Math.max(...tutte))+1, basso+6);
  const ax = m => 30+m/1440*260, ay = t => 224-(Math.min(alto,Math.max(basso,t))-basso)/(alto-basso)*130;
  for(const t of [basso+1, Math.round((basso+alto)/2), alto-1]){
    s.append(SVG("line",{x1:30,x2:290,y1:ay(t),y2:ay(t),stroke:"#26324f"}));
    scritta(s,6,ay(t)+4,t+"°","q-m","start").style.fontSize = "11px";
  }
  for(const h of [0,6,12,18,24]) scritta(s,ax(h*60),244,String(h).padStart(2,"0"),"q-m").style.fontSize = "11px";
  const sotto = SVG("path",{fill:area}), linea = SVG("path",{fill:"none",stroke:colore,"stroke-width":2.8,"stroke-linejoin":"round"});
  s.append(sotto, linea);
  if(punti.length>1) s.append(SVG("path",{d:"M"+punti.map(p=>ax(p[0]).toFixed(1)+" "+ay(p[1]).toFixed(1)).join(" L"),fill:"none",stroke:"#7fb8ff","stroke-width":2.4,"stroke-linejoin":"round","stroke-linecap":"round"}));
  s.append(SVG("line",{x1:ax(ora),x2:ax(ora),y1:88,y2:228,stroke:"#ffffff","stroke-width":1.4,"stroke-dasharray":"3 4"}));
  if(z.temp!==null) s.append(SVG("circle",{cx:ax(ora),cy:ay(z.temp),r:5,fill:"#ffffff"}));
  const pomello = SVG("circle",{cx:ax(ora),r:9,class:"q-pomello"}); if(attiva) s.append(pomello);
  if(!corta){
    s.append(SVG("rect",{x:66,y:264,width:16,height:3,fill:colore}), SVG("rect",{x:178,y:264,width:16,height:3,fill:"#7fb8ff"}));
    scritta(s,88,270,"impostata","q-m","start").style.fontSize = "12px";
    scritta(s,200,270,"misurata","q-m","start").style.fontSize = "12px";
  }
  // le fasce di oggi: quattro intorno a quella in corso, che segue la temperatura scelta
  let corrente = -1, qui = null;
  if(passi) corrente = Math.max(0, passi.filter(p=>p[0]<=ora).length-1);
  if(passi && !corta){
    const da = Math.max(0, Math.min(corrente-1, passi.length-4));
    const viste = passi.slice(da,da+4), inizio = (4-viste.length)*38.5;     // poche fasce stanno al centro
    viste.forEach((p,i)=>{
      const x = inizio+i*77, si = da+i===corrente;
      s.append(SVG("rect",{x:x+1,y:283,width:67,height:46,rx:12,fill:si?"#2d2713":"#182238",stroke:si?"#ffc857":"#182238","stroke-width":2}));
      scritta(s,x+34,300,String(Math.floor(p[0]/60)).padStart(2,"0")+":"+String(p[0]%60).padStart(2,"0"),si?"q-g":"q-m").style.fontSize = "12px";
      const t = scritta(s,x+34,321,gradi(p[1]),"q-t"); t.style.cssText = "font-size:16px;font-weight:800"; if(si) qui = t;
    });
  }else if(!corta) scritta(s,150,310,"Manuale: la temperatura resta quella scelta","q-m").style.fontSize = "13px";
  fuoco(s, z, 140, 22, 1);
  return {s:s, mostra(v){
      let d;
      if(passi){
        const t = i => i===corrente ? v : passi[i][1];
        d = "M"+ax(0)+" "+ay(t(0));
        for(let i=1;i<passi.length;i++) d += " H"+ax(passi[i][0]).toFixed(1)+" V"+ay(t(i)).toFixed(1);
        d += " H"+ax(1440);
      }else d = "M"+ax(0)+" "+ay(v)+" H"+ax(1440);
      linea.setAttribute("d",d); sotto.setAttribute("d",d+" V224 H30 Z");
      pomello.setAttribute("cy",ay(v)); pomello.style.stroke = colore;
      grande.textContent = gradi(v); if(qui) qui.textContent = gradi(v);
    },
    presa:(x,y,v) => sulPunto(x,y,[ax(ora),ay(v)]), leggi:(x,y) => basso+(224-y)/130*(alto-basso)};
}

function disegnoRighello(z, attiva){
  const s = tela(256, z), ambra = "#ffb12b", id = "sf"+(++nDisegno), taglio = SVG("clipPath",{id:id});
  taglio.append(SVG("rect",{x:6,y:146,width:288,height:102}));
  s.append(taglio, SVG("rect",{x:3,y:3,width:294,height:250,rx:18,fill:"#0d0a05",stroke:"#2b2f38","stroke-width":6}));
  scritta(s,150,32,"impostata","q-l").style.fontSize = "15px";
  const grande = scritta(s,150,100,"","q-l"); grande.style.cssText = "font-size:66px;font-weight:300";
  grande.classList.add("q-acceso");
  scritta(s,20,130,oraScritta(z),"q-l","start").style.fontSize = "16px";
  if(umidScritta(z)) scritta(s,280,130,"umidità "+umidScritta(z),"q-l","end").style.fontSize = "16px";
  s.append(SVG("line",{x1:6,x2:294,y1:146,y2:146,stroke:"#3a2a0c"}));
  const finestra = SVG("g",{"clip-path":"url(#"+id+")"}), nastro = SVG("g",{class:"q-nastro"});
  let fini = "", grosse = "";
  for(let n=5;n<=30;n++){
    const x = (n-5)*40;
    grosse += "M"+x+" 156 V192 ";
    if(n<30) for(let k=1;k<4;k++) fini += "M"+(x+k*10)+" 156 V"+(k===2?180:172)+" ";
    scritta(nastro,x,224,String(n),"q-l").style.cssText = "font-size:19px;font-weight:600";
  }
  nastro.append(SVG("path",{d:fini,stroke:"#8a6420","stroke-width":2}), SVG("path",{d:grosse,stroke:ambra,"stroke-width":3}));
  finestra.append(nastro); s.append(finestra);
  const buio = sfumatura(s, "linearGradient", {x1:0,y1:0,x2:1,y2:0}, [[0,"#0d0a05",1],[.26,"#0d0a05",0],[.74,"#0d0a05",0],[1,"#0d0a05",1]]);
  s.append(SVG("rect",{x:6,y:147,width:288,height:101,fill:buio}),
    SVG("rect",{x:148,y:146,width:4,height:102,fill:"#ff3b30",class:"q-lancetta"}));
  fuoco(s, z, 264, 14, 1);
  let x0 = 0, v0 = 0;
  return {s:s, lato:true, mostra(v){
      nastro.style.transform = "translate("+(150-(v-5)*40)+"px,0px)";
      grande.textContent = gradi(v);
    },
    presa:(x,y,v) => {x0 = x; v0 = v; return y>=140}, leggi:x => v0-(x-x0)/40};
}

function disegnoQuadrante(z, attiva){
  const s = tela(290, z);
  const g = sfumatura(s, "linearGradient", {gradientUnits:"userSpaceOnUse",x1:26,y1:0,x2:274,y2:0},
    [[0,"#1673ff"],[.22,"#63b4ff"],[.48,"#ffd9a8"],[.68,"#ff9433"],[1,"#ff5b12"]]);
  s.append(SVG("path",{d:arcoR(150,150,126,135,405),fill:"none",stroke:g,"stroke-width":17,"stroke-linecap":"round"}));
  let tacche = "";
  for(let i=0;i<=36;i++){const a = 135+i*7.5; tacche += "M"+polare(150,150,110,a)+" L"+polare(150,150,i%6===0?100:105,a)+" "}
  s.append(SVG("path",{d:tacche,stroke:"#8fa3c6","stroke-width":1.5,"stroke-linecap":"round",fill:"none"}),
    SVG("line",{x1:92,x2:208,y1:152,y2:152,stroke:"#3a4d70"}));
  scritta(s,150,98,"Impostata","q-m").style.fontSize = "15px";
  const grande = scritta(s,150,140,"","q-t"); grande.style.cssText = "font-size:44px;font-weight:800";
  scritta(s,150,174,"Misurata","q-m").style.fontSize = "13px";
  scritta(s,150,202,z.temp===null?"--":gradi(z.temp),"q-t").style.fontSize = "26px";
  s.append(SVG("path",{d:"M136 216c-5 6 5 9 0 15s0 7 0 7M150 216c-5 6 5 9 0 15s0 7 0 7M164 216c-5 6 5 9 0 15s0 7 0 7",
    fill:"none",stroke:z.fiamma?"#ff7a1f":"#2c4065","stroke-width":3,"stroke-linecap":"round",role:"img","aria-label":z.fiamma?"Riscaldamento acceso":"Riscaldamento spento"}));
  const pomello = SVG("circle",{r:15,class:"q-pomello"}); if(attiva) s.append(pomello);
  if(umidScritta(z)) scritta(s,150,278,"Umidità "+umidScritta(z),"q-t").style.cssText = "font-size:16px;font-weight:700";
  return {s:s, mostra(v){
      const [x,y] = polare(150,150,126,giro(v)); pomello.setAttribute("cx",x); pomello.setAttribute("cy",y); pomello.style.stroke = "#0a1830";
      grande.textContent = gradi(v);
    },
    presa:(x,y,v) => sulPunto(x,y,polare(150,150,126,giro(v))), leggi:(x,y) => angoloDito(150,150,x,y)};
}

function disegnoMinimal(z, attiva){
  const s = tela(122, z);
  scritta(s,150,20,"Temperatura misurata","q-t").style.fontSize = "16px";
  const t = scritta(s,150,104,z.temp===null?"--":gradi(z.temp),"q-t"); t.style.cssText = "font-size:86px;font-weight:800;letter-spacing:-3px";
  const centro = el("div","","min-centro"), valore = el("b");
  centro.append(el("span","Temperatura impostata"), valore);
  const sotto = el("div","","min-caselle"), umido = el("div","","min-casella"), stato = el("div","","min-casella");
  umido.append(el("span","Umidità"), el("b",umidScritta(z)||"--"));
  stato.append(el("span", z.attuatori && z.attuatori.length ? "Collegati" : "Riscaldamento"));
  if(z.attuatori && z.attuatori.length) stato.append(...z.attuatori.map(etichettaAttuatore));
  else stato.append(el("span", z.fiamma?"acceso":z.scalda?"in attesa":"spento", "stato-d "+(caldo(z)?"allerta":"no")));
  sotto.append(umido, stato);
  return {s:s, centro:centro, sotto:sotto, mostra(v){valore.textContent = gradi(v)}};
}

const DISEGNI_TERMO = {attuale:disegnoClassico, iride:disegnoIride, sfera:disegnoSfera, colonna:disegnoColonna, cifra:disegnoCifra,
  giornata:disegnoGiornata, righello:disegnoRighello, quadrante:disegnoQuadrante, minimal:disegnoMinimal};

function manopola(z, quale){
  const stile = quale || stileTermo(), attiva = !z.segue;
  const blocco = el("div","","manopola"+(attiva?"":" seguita")+(stile==="attuale"?"":" q q-"+stile));
  const d = DISEGNI_TERMO[stile](z, attiva), s = d.s;
  blocco.append(s);
  if(stile!=="attuale") blocco.style.setProperty("--prop", (300/Number(s.getAttribute("viewBox").split(" ")[3])).toFixed(3));
  let v = z.obiettivo;
  const mostra = () => {
    d.mostra(v); blocco.style.setProperty("--tinta", tinta(v));
    s.setAttribute("aria-valuenow",v); s.setAttribute("aria-valuetext",gradi(v));
  };
  mostra();
  const centrale = () => {if(!d.centro) return; const f = el("div","","frecce"); f.append(d.centro); return f};
  if(!attiva){
    if(d.centro) blocco.append(centrale());
    if(d.sotto) blocco.append(d.sotto);
    return blocco;
  }

  const scegli = t => {v = Math.min(30,Math.max(5,Math.round(t*10)/10)); mostra()};
  const manda = () => {
    clearTimeout(daMandare[z.id]);
    daMandare[z.id] = setTimeout(async()=>{delete daMandare[z.id]; await mandaTermostato("/api/termostato/zona/"+z.id,{comando:"imposta", temp:v})},600);
  };
  let scatto = null;       // il pallino scatta a ogni mezzo grado, come una manopola
  const segui = t => {
    if(scatto===null) scatto = Math.floor(v*2);
    scegli(t);
    if(Math.floor(v*2)!==scatto){scatto = Math.floor(v*2); if(window.raptorClick) raptorClick.tic()}
  };
  if(d.presa){
    const posto = (cx, cy) => {const r = s.getBoundingClientRect(), k = 300/r.width; return [(cx-r.left)*k, (cy-r.top)*k]};
    const molla = () => {s.onpointermove = s.onpointerup = s.onpointercancel = null; dito = false};
    if(d.lato){          // scala che scorre di lato: in su e in giu si continua a scorrere la pagina
      s.classList.add("q-lato");
      s.onpointerdown = e => {
        const [x,y] = posto(e.clientX,e.clientY);
        if(!d.presa(x,y,v)) return;
        const da = e.clientX, prima = v; let partito = false;
        s.onpointermove = m => {
          if(!partito){
            if(Math.abs(m.clientX-da)<8) return;
            partito = true; dito = true; clearTimeout(daMandare[z.id]); delete daMandare[z.id]; s.setPointerCapture(m.pointerId);
          }
          segui(d.leggi(...posto(m.clientX,m.clientY)));
        };
        s.onpointerup = () => {molla(); if(partito) manda()};
        s.onpointercancel = () => {molla(); if(partito){v = prima; mostra()}};
      };
    }else{
      // solo il pallino ferma la pagina; tutto il resto della manopola scorre come sempre
      const sopra = (cx, cy) => d.presa(...posto(cx,cy), v);
      s.addEventListener("touchstart",e=>{if(sopra(e.touches[0].clientX,e.touches[0].clientY)) e.preventDefault()},{passive:false});
      s.onpointerdown = e => {
        if(!sopra(e.clientX,e.clientY)) return;
        e.preventDefault(); dito = true; clearTimeout(daMandare[z.id]); delete daMandare[z.id];
        s.setPointerCapture(e.pointerId); segui(d.leggi(...posto(e.clientX,e.clientY)));
        s.onpointermove = m => segui(d.leggi(...posto(m.clientX,m.clientY)));
        s.onpointerup = s.onpointercancel = () => {molla(); manda()};
      };
    }
  }
  s.setAttribute("role","slider"); s.setAttribute("tabindex","0"); s.setAttribute("aria-label","Temperatura di "+z.nome);
  s.setAttribute("aria-valuemin",5); s.setAttribute("aria-valuemax",30);
  s.onkeydown = e => {
    const passo = {ArrowUp:.1,ArrowRight:.1,ArrowDown:-.1,ArrowLeft:-.1}[e.key];
    if(passo){e.preventDefault(); scegli(v+passo); manda()}
  };
  const tasti = el("div","","frecce");
  for(const [segno,passo,nome] of [["−",-.1,"Abbassa"],["+",.1,"Alza"]]){
    // un tocco cambia di un decimo; tenendo premuto va avanti da solo
    let attesa = null, ripeti = null, tenuto = false;
    const b = bottone(segno,"",()=>{if(tenuto){tenuto = false; return} scegli(v+passo); manda()});
    const lascia = () => {
      clearTimeout(attesa); clearInterval(ripeti); attesa = ripeti = null;
      if(tenuto){dito = false; manda()}
    };
    b.addEventListener("pointerdown",()=>{
      tenuto = false; clearTimeout(attesa); clearInterval(ripeti);
      attesa = setTimeout(()=>{
        tenuto = true; dito = true; clearTimeout(daMandare[z.id]); delete daMandare[z.id];
        ripeti = setInterval(()=>{if(!b.isConnected){lascia(); return} scegli(v+passo)},110);
      },450);
    });
    for(const fine of ["pointerup","pointercancel","pointerleave"]) b.addEventListener(fine,lascia);
    b.oncontextmenu = e => e.preventDefault();
    b.setAttribute("aria-label",nome); tasti.append(b);
  }
  if(d.centro) tasti.insertBefore(d.centro, tasti.lastChild);
  blocco.append(tasti);
  if(d.sotto) blocco.append(d.sotto);
  return blocco;
}

const comandaZona = (id, corpo) => () => mandaTermostato("/api/termostato/zona/"+id, corpo);
function tastiModo(id, z){
  const modi = el("div","","azioni modi");
  for(const [v,nome] of MODI) modi.append(bottone(nome, z.modo===v?"giallo":"", ()=>{
    if(v!=="programma") chiudiOrari(id);
    comandaZona(id,{comando:"modo",modo:v})();
  }));
  return modi;
}
function dalMonitor(z){
  const adesso = Date.now()/1000, alle = q => new Date(q*1000).toLocaleTimeString("it-IT",ore12({hour:"2-digit",minute:"2-digit"}));
  if(z.tocco && z.tocco.fino>adesso) return el("div","Accesa dal monitor a "+gradi(z.tocco.temp)+" fino alle "+alle(z.tocco.fino),"muto");
  if(z.pausa>adesso) return el("div","Spenta dal monitor fino alle "+alle(z.pausa),"muto");
  return null;
}
function prossimoCambio(z){
  if(z.modo!=="programma" || !z.prossimo) return null;
  const q = new Date(z.prossimo[0]*1000), oggi = q.toDateString()===new Date().toDateString();
  const domani = new Date(Date.now()+86400000).toDateString()===q.toDateString();
  return el("div",(oggi?"Alle ":domani?"Domani alle ":q.toLocaleDateString("it-IT",{weekday:"long"})+" alle ")+q.toLocaleTimeString("it-IT",ore12({hour:"2-digit",minute:"2-digit"}))+" passa a "+gradi(z.prossimo[1]),"muto");
}
const ATTUATORI = {valvola:["Valvola","aperta","chiusa"], fancoil:["Fan coil","acceso","spento"], rele:["Relè","acceso","spento"], testina:["Testina","aperta","chiusa"]};
function etichettaAttuatore(a){
  const [nome,si,no] = ATTUATORI[a.tipo];
  const testina = a.tipo==="testina";
  // una testina non e "non risponde" solo perche e impostata a meta: l'ha girata qualcuno
  const come = testina ? (a.guasto ? " non risponde" : a.acceso!==null ? " "+(a.acceso?si:no) : a.gradi!==null ? " a "+gradi(a.gradi) : " in attesa")
    : (a.acceso===null ? " non risponde" : " "+(a.acceso?si:no));
  const quanto = testina && a.percento!==null && a.percento!==undefined ? " "+a.percento+"%" : "";
  const muto = testina ? a.guasto : a.acceso===null;
  const moto = testina && !a.guasto && a.moto!==null && a.moto!==undefined;
  const s = el("span", moto ? nome+(a.moto?" in apertura…":" in chiusura…") : nome+come+quanto, "stato-d "+(moto?"moto":muto?"ko":a.acceso?"allerta":"no"));
  s.title = a.nome; return s;
}

function cartaCasa(){
  const t = dati.termostato, casa = t.casa, c = el("div","","zona centrale"+(casa.fiamma?" scalda":"")+classeTermo());
  c.dataset.nome = "Casa"; if(casa.fiamma) c.dataset.fiamma = "1";
  const testa = el("div","","capo");
  testa.append(el("div","Casa","nome"), el("span", casa.riferimento?"Sensore di riferimento: "+casa.riferimento:"Comando centrale","muto"));
  const stato = el("div","","azioni");
  stato.append(el("span", scrittaCaldaia(t), "stato-d "+coloreCaldaia(t)),
    el("span", casa.riferimento ? "La caldaia la decide "+casa.riferimento : t.chiedono===1?"1 stanza chiede caldo":t.chiedono+" stanze chiedono caldo", "stato-d no"));
  const modi = tastiModo("casa",casa);
  c.append(testa, manopola(Object.assign({id:"casa", nome:"Casa"}, casa)), stato, modi);
  const m = dalMonitor(casa); if(m) c.append(m);
  const p = prossimoCambio(casa); if(p) c.append(p);
  const fine = el("div","","azioni");
  if(casa.modo==="programma") (TOCCO ? modi : fine).append(bottone(TOCCO?"Orari":"Orari di Casa","orari",apriOrariCasa));
  c.append(el("div","Comanda tutte le stanze","muto comanda-tutte"), fine);
  return c;
}

const scrittaCaldaia = t => t.accesa ? (t.caldaia_accesa ? "Caldaia accesa" : t.caldaia.length ? "Contatto il relè…" : "Manca il relè caldaia")
  : t.attesa ? "Aprono le valvole" : "Caldaia spenta";
const coloreCaldaia = t => t.accesa && !t.caldaia_accesa ? (t.caldaia.length ? "no" : "ko") : t.accesa || t.attesa ? "allerta" : "no";
function rigaEta(d){
  if(!d.ritardo) return el("div","🕒 Aggiornato "+fa(d.eta),"eta");
  return el("div","⚠ Non si fa sentire: ultimo dato "+fa(d.eta)+". Controlla pila e distanza.","eta tardi");
}
function cartaZona(z){
  const t = dati.termostato, c = el("div","","zona"+(z.fiamma?" scalda":"")+classeTermo());
  c.dataset.nome = z.nome; if(z.fiamma) c.dataset.fiamma = "1";
  const rotto = z.guasto.length > 0;
  const [scritta, classe] = rotto ? ["Non risponde","ko"] : !z.buono ? ["Sensore in attesa","ko"] : z.gelo ? ["Antigelo in azione","allerta"] : !t.attivo ? ["Non attivo","no"]
    : z.scalda && z.fiamma ? ["Riscalda","allerta"] : z.scalda && t.attesa ? ["Aprono le valvole","allerta"]
    : z.scalda && z.chiama && !t.caldaia.length ? ["Manca il relè caldaia","ko"] : z.scalda ? ["Contatto il relè…","no"] : !z.chiama && !z.attuatori.length ? ["Solo lettura","no"] : ["A temperatura","si"];
  const testa = el("div","","capo"), imposta = bottone("+","associa",()=>associa(z));
  imposta.title = "Associa valvole o relè a "+z.nome; imposta.setAttribute("aria-label",imposta.title);
  testa.append(el("div",z.nome,"nome"), imposta, el("span",scritta,"stato-d "+classe));
  c.append(testa);
  if(rotto){
    const a = el("div","⚠ "+[...new Set(z.guasto)].join(", ")+" non risponde: il riscaldamento potrebbe non essere acceso. Controlla che sia alimentato.","guasto");
    a.setAttribute("role","alert"); c.append(a);
  }
  c.append(manopola(rotto ? Object.assign({},z,{fiamma:false}) : z), el("div",z.nome_sensore,"muto"));
  const chip = el("div","","azioni collegati");
  if(z.attuatori.length) chip.append(...z.attuatori.map(etichettaAttuatore));
  else chip.append(el("span",z.chiama ? "Nessuna valvola: accende solo la caldaia" : "Nessun dispositivo associato: non accende nulla","muto"));
  c.append(chip);
  const modi = z.segue ? null : tastiModo(z.id,z);
  c.append(modi || el("div","Comanda Casa","muto"));
  const m = z.segue ? null : dalMonitor(z); if(m) c.append(m);
  const p = prossimoCambio(z); if(p) c.append(p);
  if(!z.segue && z.modo==="programma"){
    const fine = el("div","","azioni");
    (TOCCO ? modi : fine).append(bottone("Orari","orari",()=>apriOrariZona(z)));
    if(!TOCCO) c.append(fine);
  }
  const d = dati.dispositivi.find(d=>d.id===z.sensore);
  if(d && d.eta!==null){const piede = el("div","","piede"); piede.append(rigaEta(d)); c.append(piede)}
  return c;
}

function elencoZone(){
  const t = dati.termostato, testa = $("#generale"), l = $("#zone"); if(!testa || !l) return;
  if(dito || sfoglia.mossa || Object.keys(daMandare).length || document.querySelector("#zone .gira, #generale .gira")) return;    // non ridisegnare sotto il dito
  const g = el("div","","riquadro generale barra"); g.style.marginTop = "0";
  const leva = el("button","","leva"+(t.attivo?" on":""));
  leva.setAttribute("role","switch"); leva.setAttribute("aria-checked",t.attivo);
  leva.title = t.attivo?"Termostato attivo":"Termostato spento"; leva.setAttribute("aria-label",leva.title);
  leva.append(el("i"), el("span",t.attivo?"Attivo":"Spento"));
  leva.onclick = () => {leva.disabled = true; mandaTermostato("/api/termostato/generale",{attivo:!t.attivo, caldaia:t.caldaia})};
  const cambia = corpo => () => mandaTermostato("/api/termostato/generale", Object.assign({attivo:t.attivo, caldaia:t.caldaia}, corpo));
  // due scritte: quella corta serve sul telefono, per stare in una riga sola
  const doppia = (b, lunga, corta) => {b.replaceChildren(el("span",lunga,"lungo"), el("span",corta,"corto")); b.setAttribute("aria-label",lunga); return b};
  const scelta = el("div","","seg");
  for(const [v,nome,corto] of [[true,"Centralizzato","Centrale"],[false,"Per stanza","Stanze"]]){
    const b = el("button","",t.centralizzato===v?"si":""); b.type = "button"; doppia(b,nome,corto);
    b.onclick = () => {chiudiOrari(); cambia({centralizzato:v})()};
    b.setAttribute("aria-pressed", t.centralizzato===v); scelta.append(b);
  }
  const e = t.esterno, temperatura = !e.id ? "" : e.buono ? gradi(e.temp) : "⚠";
  const freddo = bottone("", t.antigelo?"gelo on":"gelo", ()=>{
    if(!t.antigelo && !e.id && !TOCCO) scegliEsterno(cambia); else finestraGelo(cambia);
  });
  doppia(freddo, "❄ Antigelo"+(temperatura?" · "+temperatura:""), t.antigelo && temperatura ? "❄ "+temperatura : "❄ Antigelo");
  freddo.setAttribute("aria-label","Antigelo"); freddo.setAttribute("aria-pressed", t.antigelo);
  freddo.title = "Antigelo "+(t.antigelo?"inserito":"spento")+(e.id?" · "+e.nome:"");
  g.append(leva, scelta);
  // la caldaia si segnala solo quando scalda (o sta per farlo)
  if(t.accesa || t.attesa){
    const fiamma = el("span",t.accesa?"🔥":"⏳","fiammetta"); fiamma.title = scrittaCaldaia(t); g.append(fiamma);
  }
  g.append(freddo);
  const muta = t.caldaia_muta.length > 0;
  if(muta || (t.accesa && !t.caldaia.length))
    g.append(el("div", muta?"⚠ Il relè della caldaia non risponde":"⚠ Manca il relè della caldaia", "avviso-caldaia"));
  testa.replaceChildren(g);
  const libere = t.centralizzato ? [] : t.liberi;
  l.replaceChildren(...(t.centralizzato?[cartaCasa()]:[]), ...t.zone.map(cartaZona), ...libere.map(cartaZona));
  if(!t.zone.length && !libere.length) l.append(el("div","Aggiungi la prima stanza: scegli un sensore di temperatura e le sue valvole.","riquadro"));
  const via = $("#rimuovi-stanza"); if(via) via.hidden = !t.zone.length && !libere.length;
  impagina();
}

let inModifica = null, compila = null, annullaModifica = null;
// menu con i titoli delle stanze (quelle della pagina Sensori); voci: [valore, nome, id dispositivo]
function scelteStanze(voci){
  const s = el("select"), stanze = dati.stanze.stanze;
  const opzione = ([v,t]) => {const o = el("option",t); o.value = v; return o};
  const gruppo = (titolo, elenco) => {if(!elenco.length) return; const g = el("optgroup"); g.label = titolo; g.append(...elenco.map(opzione)); s.append(g)};
  const dentro = voci.filter(v=>v[2]);
  if(stanze.length){
    for(const z of stanze) gruppo(z.nome, dentro.filter(v=>stanzaDi(v[2])===z));
    gruppo("Senza stanza", dentro.filter(v=>!stanzaDi(v[2])));
    gruppo("Altro", voci.filter(v=>!v[2]));
  }else s.append(...voci.map(opzione));
  s.selectedIndex = 0;
  return s;
}
// ------- sistema di allarme
async function chiediPin(titolo){
  // non e un campo "password", se no il browser chiede di salvarlo: le cifre si nascondono con lo stile
  const i = $("#avviso input"), nascondi = CSS.supports("-webkit-text-security","disc");
  i.type = nascondi ? "text" : "password"; if(nascondi) i.style.webkitTextSecurity = "disc";
  i.inputMode = "numeric"; i.autocomplete = "off";
  const v = await finestrella({titolo:titolo, testo:"Scrivi il PIN", valore:""});
  i.type = "text"; i.style.webkitTextSecurity = ""; i.inputMode = ""; return v;
}
const DISEGNI_ALLARME = {
  chiuso: '<rect x="5" y="11" width="14" height="10" rx="2"/><path d="M8 11V7a4 4 0 0 1 8 0v4"/><circle cx="12" cy="16" r="1.3"/>',
  aperto: '<rect x="5" y="11" width="14" height="10" rx="2"/><path d="M8 11V7a4 4 0 0 1 8 0"/><circle cx="12" cy="16" r="1.3"/>',
  luna: '<path d="M20 14.5A8.5 8.5 0 0 1 9.5 4a8.5 8.5 0 1 0 10.5 10.5z"/>',
  casa: '<path d="M4 11l8-7 8 7"/><path d="M6 10v10h12V10"/><path d="M10 20v-6h4v6"/>',
  zampa: '<circle cx="6.5" cy="10" r="1.8"/><circle cx="10" cy="6" r="1.8"/><circle cx="14" cy="6" r="1.8"/><circle cx="17.5" cy="10" r="1.8"/><path d="M12 11c-2.500 0-5 4-5 6.500 0 3 3 1.500 5 1.500s5 1.500 5-1.500c0-2.500-2.500-6.500-5-6.500z"/>',
  porta: '<path d="M6 21V4l10-1v19z"/><path d="M4 21h16"/><circle cx="13" cy="12" r="1"/>',
  movimento: '<circle cx="13" cy="4.500" r="2"/><path d="M11 9l-3 2v3M11 9l3 2 3 1M11 9l-1 6 4 3v4M10 15l-3 6"/>',
  vibrazione: '<rect x="8" y="8" width="8" height="8" rx="2.500"/><path d="M5 8q-2.500 4 0 8M19 8q2.500 4 0 8M2 6q-3.500 6 0 12M22 6q3.500 6 0 12"/>',
  campana: '<path d="M6 17V11a6 6 0 0 1 12 0v6l2 2H4z"/><path d="M10 21h4"/>'
};
const disegnoAllarme = (nome, lato) => {const s = el("span","","segno-al"); s.innerHTML = '<svg viewBox="0 0 24 24" width="'+lato+'" height="'+lato+'" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round">'+DISEGNI_ALLARME[nome]+'</svg>'; return s};
const NOMI_ICONE = [["luna","Luna"],["casa","Casa"],["zampa","Zampa (animale in casa)"]], NOMI_COLORI = [["blu","Blu"],["viola","Viola"],["turchese","Turchese"]];
function disegnoSensore(s, lato){
  if(s.tipo!=="porta") return disegnoAllarme(s.tipo==="vibrazione"?"vibrazione":"movimento",lato);
  const x = el("span","","segno-al"), tipo = s.apertura||"porta";
  x.innerHTML = disegnoApertura(tipo, +(document.documentElement.dataset["icona_"+tipo]||1), !!s.attivo, lato);
  return x;
}
// prima di inserire: per ogni sensore non a posto si sceglie se escluderlo; risponde con gli esclusi, o null se si annulla
function chiediAperti(elenco){
  return new Promise(fatto=>{
    const d = el("dialog","","al-aperti"), fuori = new Set(); d.id = "aperti";
    const chiudi = esito => {d.close(); d.remove(); fatto(esito)};
    d.append(el("h3","Sensori non pronti"), el("div","Scegli cosa fare per ciascuno.","muto"));
    for(const s of elenco){
      const riga = el("div","","al-pronto"), testa = el("div","","al-testa"), due = el("div","","al-due");
      testa.append(disegnoSensore(s,46), el("b",s.nome+(s.tipo==="porta"?" · aperto":s.tipo==="vibrazione"?" · vibrazione":" · movimento")));
      const si = bottone(s.tipo==="porta"?"Includi quando si chiude":"Includi quando è fermo","al-si scelto",()=>segna(false));
      const no = bottone("Escludi","al-no",()=>segna(true));
      const segna = escludi => {
        escludi ? fuori.add(s.id) : fuori.delete(s.id);
        no.classList.toggle("scelto",escludi); si.classList.toggle("scelto",!escludi);
        no.setAttribute("aria-pressed",escludi); si.setAttribute("aria-pressed",!escludi);
      };
      segna(false); due.append(no, si); riga.append(testa, due); d.append(riga);
    }
    const fine = el("div","","al-due");
    fine.append(bottone("Annulla","",()=>chiudi(null)), bottone("Inserisci","rosso",()=>chiudi([...fuori])));
    d.append(fine); d.addEventListener("cancel", e=>{e.preventDefault(); chiudi(null)});
    document.body.append(d); d.showModal();
  });
}
function paginaAllarme(){
  if($("#allarme")) return;
  const radice = el("div"); radice.id = "allarme";
  const sopra = el("div","","riquadro all-stato"), cerchio = el("div","","al-cerchio"), scritta = el("div","Leggo...","all-scritta"), causa = el("div","","muto"), tasti = el("div","","al-tasti");
  sopra.style.marginTop = "0"; sopra.append(cerchio, scritta, causa, tasti);
  const conf = el("div"), apri = el("button","","al-apri"), freccia = el("span","▾"), scrittaApri = el("span"), bloccate = el("div","","muto al-bloccate");
  apri.type = "button"; apri.append(scrittaApri, freccia); conf.id = "al-impostazioni"; conf.hidden = true;
  const mostra = aperte => {conf.hidden = !aperte; freccia.textContent = aperte ? "▴" : "▾"; apri.setAttribute("aria-expanded",aperte)};
  apri.onclick = () => mostra(conf.hidden);
  mostra(false); scrittaApri.textContent = "⚙ Impostazioni allarme"; apri.disabled = true;
  const scattati = el("div","","al-scattati");
  const riquadri = el("div"); riquadri.id = "al-riquadri";
  radice.append(sopra, scattati, riquadri, apri, bloccate, conf); $("#vista").append(radice);
  let st = null, fatta = "";
  const aperte = new Set();          // le tendine lasciate aperte restano aperte quando la pagina si ridisegna
  const chiama = async (url, corpo) => {
    const x = await invia(url, corpo).catch(()=>null);
    if(!x){avvisa("Allarme","Sistema non raggiungibile"); return null}
    const j = await x.json().catch(()=>({}));
    if(!x.ok){avvisa("Allarme", typeof j.detail==="string"?j.detail:"Dati non validi"); return null}
    return j;
  };
  const inserisci = async modo => {
    let j = await chiama("/api/allarme/inserisci",{modo:modo});
    if(j && j.aperti){
      const escludi = await chiediAperti(j.aperti); if(escludi===null) return;
      j = await chiama("/api/allarme/inserisci",{modo:modo, conferma:true, escludi:escludi});
    }
    leggi();
  };
  const disinserisci = async () => {
    let pin = "";
    if(st.ha_pin){pin = await chiediPin("Disinserisci"); if(pin===null) return}
    if(await chiama("/api/allarme/disinserisci",{pin:pin})) leggi();
  };
  let tastiDi = null, disegnato = "";
  const tondo = (nome, icona, colore, attivo, spento, azione) => {
    const b = el("button","","al-tondo c-"+colore+(attivo?" att":"")); b.type = "button"; b.disabled = spento;
    const c = el("span","","al-giro"); c.append(disegnoAllarme(icona,28));
    b.append(c, el("span",nome,"al-nome")); b.onclick = azione; return b;
  };
  const stato = () => {
    const parziali = st.conf.parziali, m = parziali.find(x=>x.id===st.modo);
    const nome = st.modo==="totale" ? "Totale" : m ? m.nome : "";
    const ritardo = st.fase==="uscita" || st.fase==="entrata";
    const colore = st.fase==="spento" ? "verde" : ritardo ? "arancio" : st.fase==="allarme" || st.modo==="totale" ? "rosso" : m ? m.colore : "blu";
    const icona = st.fase==="spento" ? "aperto" : st.fase==="allarme" ? "campana" : st.fase==="inserito" && m ? m.icona : "chiuso";
    scritta.textContent = st.fase==="spento" ? "Disinserito" : st.fase==="uscita" ? nome+" · esci: mancano "+st.mancano+" secondi"
      : st.fase==="entrata" ? "Disinserisci! "+st.mancano+" secondi" : st.fase==="allarme" ? "ALLARME" : "Inserito · "+nome;
    sopra.dataset.fase = st.fase; sopra.dataset.colore = colore;
    if(disegnato!==icona){disegnato = icona; cerchio.replaceChildren(disegnoAllarme(icona,74))}
    causa.textContent = st.fase==="entrata" || st.fase==="allarme" ? st.causa : "";
    apri.disabled = !!st.modo; bloccate.textContent = st.modo ? "Disinserisci l'allarme per cambiare le impostazioni." : "";
    if(st.modo) mostra(false);
    const scheda = x => {
      const s = st.sensori.find(y=>y.id===x.id), b = el("div","","al-scheda"+(st.modo?(st.fase==="entrata"?" ritardo":" viva"):"")), t = el("div");
      t.append(el("b",x.nome), el("div",(x.tipo==="porta"?"Porta o finestra aperta":x.tipo==="vibrazione"?"Vibrazione rilevata":"Movimento rilevato")+" alle "+x.ora,"muto"));
      if(x.tipo==="porta" && s) t.append(el("span",s.aperto?"Ancora aperta":"Ora chiusa","stato-d "+(s.aperto?(st.fase==="entrata"?"allerta":"ko"):"si")));
      b.append(disegnoAllarme(x.tipo==="porta"?"porta":x.tipo==="vibrazione"?"vibrazione":"movimento",34), t); return b;
    };
    disegnaRiquadri();
    const memoria = JSON.stringify([st.scattati, st.modo, st.fase, st.sensori.map(s=>s.aperto)]);
    if(scattati.dataset.memoria!==memoria){
      scattati.dataset.memoria = memoria;
      scattati.replaceChildren(...(st.scattati.length ? [el("h3",!st.modo?"Ultimo allarme":st.fase==="entrata"?"Disinserisci: rilevato":"Sensori in allarme"), ...st.scattati.map(scheda)] : []));
    }
    const chiave = JSON.stringify([st.modo, parziali]);
    if(tastiDi===chiave) return;
    tastiDi = chiave;
    const inserito = !!st.modo;
    tasti.replaceChildren(
      tondo("Inserisci totale","chiuso","rosso", st.modo==="totale", inserito && st.modo!=="totale", ()=>{if(!inserito) inserisci("totale")}),
      tondo("Disinserisci","aperto","verde", !inserito, false, ()=>{if(inserito) disinserisci()}),
      ...parziali.map(x=>tondo(x.nome, x.icona, x.colore, st.modo===x.id, inserito && st.modo!==x.id, ()=>{if(!inserito) inserisci(x.id)})));
  };
  // un riquadro per sensore: verde a posto, rosso aperto o in movimento, giallo escluso
  let ordina = false;
  const disegnaRiquadri = () => {
    if(st.modo) ordina = false;
    const ritardo = st.fase==="uscita" || st.fase==="entrata", chiamati = st.scattati.map(x=>x.id);
    // disinserito: i sensori spuntati in almeno una modalita; inserito: solo quelli della modalita in corso
    const modalita = st.modo ? [st.modo] : ["totale", ...st.conf.parziali.map(x=>x.id)];
    const scelti = new Set(modalita.flatMap(m=>st.conf.modi[m]||[]));
    const visibili = st.sensori.filter(s=>scelti.has(s.id));
    const chiave = JSON.stringify([st.sensori, [...scelti], st.esclusi, st.esclusi_ora, st.modo, st.fase, chiamati, ordina, dati && dati.stanze]);
    // mentre si sposta non si ridisegna, altrimenti il riquadro scappa da sotto il dito
    if(riquadri.dataset.chiave===chiave || (ordina && riquadri.querySelector(".preso"))) return;
    riquadri.dataset.chiave = chiave;
    const g = el("div","","al-griglia"+(ordina?" ordina":""));
    const salvaOrdine = async () => {
      // le schede nascoste tengono il loro posto: si riordinano solo quelle che si vedono
      const mosse = [...g.children].map(x=>x.dataset.id), coda = [...mosse];
      const ids = st.sensori.map(s=>mosse.includes(s.id) ? coda.shift() : s.id);
      st.sensori.sort((a,b)=>ids.indexOf(a.id)-ids.indexOf(b.id));
      await chiama("/api/allarme/ordine",{ids:ids}); leggi();
    };
    const trascina = b => e => {
      e.preventDefault(); b.classList.add("preso");
      const muovi = ev => {
        const sopraDi = document.elementFromPoint(ev.clientX, ev.clientY);
        const altro = sopraDi && sopraDi.closest(".al-tessera");
        if(!altro || altro===b || altro.parentElement!==g) return;
        // si spostano gli altri: il riquadro preso resta nel documento e il dito non lo perde
        const tutti = [...g.children], i = tutti.indexOf(b), j = tutti.indexOf(altro);
        if(j>i) for(let k=i+1;k<=j;k++) g.insertBefore(tutti[k], b);
        else for(let k=i-1;k>=j;k--) g.insertBefore(tutti[k], b.nextSibling);
      };
      const lascia = () => {
        removeEventListener("pointermove",muovi); removeEventListener("pointerup",lascia); removeEventListener("pointercancel",lascia);
        b.classList.remove("preso"); salvaOrdine();
      };
      addEventListener("pointermove",muovi); addEventListener("pointerup",lascia); addEventListener("pointercancel",lascia);
    };
    const tessera = s => {
      const fuori = st.esclusi.includes(s.id), perOra = st.esclusi_ora.includes(s.id);
      // chi ha fatto scattare resta evidenziato anche se si richiude: arancione nel ritardo, poi rosso
      const chiamato = !!st.modo && chiamati.includes(s.id) && (st.fase==="entrata" || st.fase==="allarme");
      const che = fuori || perOra ? "escluso" : chiamato ? (ritardo?"ritardo":"rosso") : s.attivo===null ? "ignoto" : s.attivo ? (ritardo?"ritardo":"rosso") : "verde";
      const b = el("button","","al-tessera "+che), z = stanzaDi(s.id); b.type = "button"; b.disabled = !!st.modo; b.dataset.id = s.id;
      const sotto = ordina ? "⇅ Sposta" : fuori ? "Escluso" : perOra ? "Escluso questa volta" : s.attivo===null ? "Nessun dato"
        : s.tipo==="porta" ? (s.attivo?"Aperto":"Chiuso") : (s.attivo?(s.tipo==="vibrazione"?"Vibrazione":"Movimento"):"Fermo");
      b.append(el("span",z?z.nome:"Senza stanza","al-zona"), disegnoSensore(s,40), el("span",s.nome,"al-nome"), el("small",sotto));
      if(ordina) b.onpointerdown = trascina(b);
      else{
        b.setAttribute("aria-pressed",fuori);
        b.onclick = async () => {if(await chiama("/api/allarme/escludi",{id:s.id, escluso:!fuori})) leggi()};
      }
      return b;
    };
    g.append(...visibili.map(tessera));
    const testa = el("div","","al-testata");
    testa.append(el("h3","Sensori"));
    if(!st.modo && visibili.length>1) testa.append(bottone(ordina?"✓ Fatto":"⇅ Ordina", "al-ordina"+(ordina?" giallo":""), ()=>{ordina = !ordina; disegnaRiquadri()}));
    if(st.sensori.length && !visibili.length){
      riquadri.replaceChildren(testa, el("div","Nessun sensore scelto: spuntali in Impostazioni allarme e premi Salva allarme.","muto al-bloccate"));
      return;
    }
    riquadri.replaceChildren(...(st.sensori.length ? [testa, g, el("div", st.modo ? "Con l'allarme inserito i sensori non si possono escludere."
      : ordina ? "Trascina le schede dove vuoi, poi premi Fatto." : "Tocca un sensore per escluderlo, toccalo di nuovo per riammetterlo.","muto al-bloccate")] : []));
  };
  const modulo = () => {
    const c = st.conf, riquadro = titolo => {const r = el("div","","riquadro"); r.append(el("h3",titolo)); conf.append(r); return r};
    // una tendina: si vede il titolo con il riassunto, il resto si apre con un tocco
    const tendina = (dove, chiave, titolo, classe) => {
      const d = el("details","","al-tendina"+(classe?" "+classe:"")), t = el("summary"), nome = el("span",titolo,"al-titolo"), quanto = el("small");
      t.append(nome, quanto); d.append(t); d.open = aperte.has(chiave); d.dataset.chiave = chiave;
      d.addEventListener("toggle", ()=>{d.open ? aperte.add(chiave) : aperte.delete(chiave)});
      d.titolo = x => {nome.textContent = x}; d.riassunto = x => {quanto.textContent = x}; dove.append(d); return d;
    };
    // le voci di una categoria, con «Tutti» e «Nessuno»
    const gruppo = (dove, chiave, titolo, voci, scelte_, cambia, femminile) => {
      const d = tendina(dove, chiave, titolo, "al-gruppo"), lista = el("div","","associa-lista allarmi"), caselle = [];
      const conta = () => d.riassunto(caselle.filter(x=>x[1].checked).length+" di "+voci.length);
      for(const v of voci){
        const [l,i] = spunta(v.testo, v.sotto, scelte_.includes(v.id));
        i.onchange = () => {cambia(v.id, i.checked); conta()};
        caselle.push([v.id,i]); lista.append(l);
      }
      const tutte = si => () => {for(const [id,i] of caselle) if(i.checked!==si){i.checked = si; cambia(id,si)} conta()};
      const tasti = el("div","","azioni al-tutti");
      tasti.append(bottone(femminile?"Tutte":"Tutti","",tutte(true)), bottone(femminile?"Nessuna":"Nessuno","",tutte(false)));
      if(voci.length>1) d.append(tasti);
      d.append(lista); conta(); return caselle;
    };
    conf.replaceChildren();
    const spunta = (testo, sotto, si) => {const l = el("label","","scelta-d"), i = el("input"), t = el("span",testo); i.type = "checkbox"; i.checked = si; if(sotto) t.append(el("small",sotto)); l.append(i,t); return [l,i]};
    // modalita: quali sensori sorveglia ciascuna
    const modi = [{id:"totale", nome:"Totale", sensori:[...(c.modi.totale||[])]},
      ...c.parziali.map(x=>({...x, sensori:[...(c.modi[x.id]||[])]}))];
    const rs = tendina(conf,"modi","Modalità e sensori","riquadro"), schede = el("div");
    let disegnaOrari = () => {};
    const contaModi = () => rs.riassunto(modi.length+(modi.length===1?" modalità":" modalità")+" · "+st.sensori.length+(st.sensori.length===1?" sensore":" sensori"));
    const disegnaModi = () => {
      schede.replaceChildren();
      for(const m of modi){
        const fisso = m.id==="totale", b = tendina(schede,"modo-"+m.id,"","al-modo c-"+(fisso?"rosso":m.colore));
        const riassumi = () => {
          b.titolo(fisso ? "Totale" : m.nome || "(senza nome)");
          const n = m.sensori.filter(id=>st.sensori.some(s=>s.id===id)).length;
          b.riassunto(n+(n===1?" sensore":" sensori"));
        };
        if(fisso) b.append(el("div","Fuori casa: di solito tutti i sensori.","muto"));
        else{
          const nome = el("input"), icona = scelte(NOMI_ICONE), colore = scelte(NOMI_COLORI), g = el("div","","modulo");
          nome.value = m.nome; nome.maxLength = 24; nome.placeholder = "Es. Cane in casa";
          nome.oninput = () => {m.nome = nome.value; riassumi()}; nome.onchange = () => disegnaOrari();
          icona.value = m.icona; icona.onchange = () => {m.icona = icona.value};
          colore.value = m.colore; colore.onchange = () => {b.classList.remove("c-"+m.colore); m.colore = colore.value; b.classList.add("c-"+m.colore)};
          g.append(campo("Nome della modalità",nome), campo("Disegno",icona), campo("Colore",colore));
          b.append(g);
        }
        const cambia = (id,si) => {m.sensori = si ? [...m.sensori.filter(x=>x!==id), id] : m.sensori.filter(x=>x!==id); riassumi()};
        for(const [tipo,titolo,sotto] of [["porta","Porte e finestre","Porta o finestra"],["movimento","Movimento","Movimento"],["vibrazione","Vibrazione","Vibrazione"]]){
          const suoi = st.sensori.filter(s=>s.tipo===tipo);
          if(!suoi.length) continue;
          gruppo(b, "modo-"+m.id+"-"+tipo, titolo, suoi.map(s=>({id:s.id, testo:s.nome+(s.aperto?" · aperta":""), sotto:sotto})), m.sensori, cambia);
        }
        if(!fisso) b.append(bottone("Elimina modalità","rosso",async()=>{
          if(!await finestrella({titolo:"Elimina modalità", pericolo:true, ok:"Elimina", testo:"Eliminare «"+m.nome+"»? Vale dopo aver premuto Salva allarme."})) return;
          modi.splice(modi.indexOf(m),1); disegnaModi(); disegnaOrari();
        }));
        riassumi();
      }
      contaModi();
    };
    if(!st.sensori.length) rs.append(el("div","Non ci sono ancora sensori di porta, movimento o vibrazione.","muto"));
    disegnaModi();
    rs.append(schede, bottone("+ Nuova modalità parziale","",()=>{
      if(modi.length>6){avvisa("Allarme","Al massimo 6 modalità parziali"); return}
      const id = "m"+Date.now().toString(36); aperte.add("modo-"+id);
      modi.push({id:id, nome:"", icona:"casa", colore:"blu", sensori:[]}); disegnaModi(); disegnaOrari();
    }));
    const movimenti = st.sensori.filter(s=>s.tipo==="movimento");
    if(movimenti.length){
      const rm = tendina(conf,"conferma","Conferma del movimento","riquadro");
      rm.riassunto(movimenti.length+(movimenti.length===1?" sensore":" sensori"));
      for(const s of movimenti){
        const b = tendina(rm,"conferma-"+s.id,s.nome,"al-gruppo");
        // le scelte del sensore si leggono solo quando si apre: con cento sensori non si chiede tutto insieme
        const riempi = () => {if(b.open && !b.dataset.pieno){b.dataset.pieno = "1"; b.append(confermaSensore(s.id))}};
        b.addEventListener("toggle", riempi); riempi();
      }
    }
    // tempi e sirena
    const rt = tendina(conf,"tempi","Tempi e sirena","riquadro"), g = el("div","","modulo");
    const tempi = [0,10,15,30,45,60,90,120].map(n=>[n, n?n+" secondi":"Subito"]);
    const uscita = scelte(tempi), entrata = scelte(tempi), minuti = scelte([1,2,3,5,10,15].map(n=>[n, n+(n===1?" minuto":" minuti")]));
    const sirena = scelte([["","Nessuna sirena"], ...st.uscite.map(u=>[u.chiave,u.nome])]);
    uscita.value = c.uscita; entrata.value = c.entrata; minuti.value = c.minuti; sirena.value = c.sirena;
    const contaTempi = () => rt.riassunto((sirena.value ? "sirena "+minuti.value+" min" : "nessuna sirena")+" · rientro "+entrata.value+" s");
    sirena.onchange = minuti.onchange = entrata.onchange = contaTempi; contaTempi();
    g.append(campo("Tempo per uscire",uscita), campo("Tempo per rientrare",entrata), campo("Relè della sirena",sirena), campo("La sirena suona per",minuti));
    rt.append(g, el("div","Il riscaldamento non compare tra i relè. Avviso Telegram: "+(st.telegram?"attivo.":"configura prima Telegram in Impostazioni, Notifiche."),"muto"));
    // luci, divise per categoria
    const rl = tendina(conf,"luci","Luci da accendere quando scatta","riquadro"), luci = new Set(c.luci.filter(x=>st.uscite.some(u=>u.chiave===x)));
    const contaLuci = () => rl.riassunto(luci.size ? luci.size+(luci.size===1?" scelta":" scelte") : "nessuna");
    for(const [genere,titolo] of [["luce","Luci"],["presa","Prese"],["fancoil","Fancoil"],["valvola","Valvole"],["","Altri relè"]]){
      const suoi = st.uscite.filter(u=>(u.genere||"")===genere);
      if(suoi.length) gruppo(rl, "luci-"+(genere||"altri"), titolo, suoi.map(u=>({id:u.chiave, testo:u.nome, sotto:""})), [...luci],
        (id,si)=>{si ? luci.add(id) : luci.delete(id); contaLuci()}, genere!=="fancoil" && genere!=="");
    }
    if(!st.uscite.length) rl.append(el("div","Non ci sono relè da accendere.","muto"));
    contaLuci();
    // il suono della notifica sul telefono
    const rn = tendina(conf,"suono","Suono della notifica","riquadro"), avviso = {...st.avviso}, corpo = el("div");
    const come = scelte([["suono","Vibrazione e suono forte"],["chiamata","Vibrazione e suoneria delle chiamate"],["vibra","Solo vibrazione"],["solo_chiamata","Solo suoneria delle chiamate"]]);
    come.value = avviso.come;
    const lista = el("div","","associa-lista al-suoni"), forte = spunta("Alza il volume al massimo mentre suona","Poi torna com'era.",avviso.forte);
    forte[1].onchange = () => {avviso.forte = forte[1].checked};
    let lettore = null;
    const ascolta = id => {if(lettore) lettore.pause(); lettore = new Audio("/api/suono/"+id+".wav"); lettore.play().catch(()=>avvisa("Suono","Questo browser non riesce a riprodurlo"))};
    for(const [id,nome] of st.suoni){
      const riga = el("div","","al-suono"), [l,i] = spunta(nome,"",avviso.suono===id);
      i.type = "radio"; i.name = "al-suono";
      i.onchange = () => {avviso.suono = id; ascolta(id); contaSuono()};
      riga.append(l, bottone("▶ Ascolta","",()=>ascolta(id))); lista.append(riga);
    }
    const contaSuono = () => {
      const suo = (st.suoni.find(x=>x[0]===avviso.suono)||["",""])[1];
      rn.riassunto(avviso.come==="suono" ? suo+" e vibrazione" : come.selectedOptions[0].textContent);
      lista.hidden = avviso.come!=="suono"; forte[0].hidden = avviso.come==="vibra";
    };
    come.onchange = () => {avviso.come = come.value; contaSuono()};
    const g2 = el("div","","modulo"), g3 = el("div","","associa-lista allarmi"); g2.append(campo("Come ti avvisa il telefono",come)); g3.append(forte[0]);
    corpo.append(g2, lista, g3);
    rn.append(corpo, el("div", st.suoneria.via==="ntfy" ? "Vale per l'app Raptor Hub. Adesso le notifiche arrivano con l'app ntfy: lì il suono si sceglie dentro ntfy."
      : "Vale per l'app Raptor Hub dalla versione 1.4, su tutti i telefoni. Premi Salva allarme perché diventi quello in uso.","muto"));
    if(st.suoneria.attivo) rn.append(bottone("Prova sul telefono","",async()=>{
      if(!await chiama("/api/ntfy/prova")) return;
      await finestrella({titolo:"Il telefono sta suonando", ok:"Ferma la suoneria", testo:"Suona con la scelta salvata."});
      await chiama("/api/ntfy/ferma",{});
    }));
    contaSuono();
    // orari
    const ro = riquadro("Orari automatici"), elenco = el("div"), orari = c.orari.map(o=>({...o, giorni:[...o.giorni]}));
    disegnaOrari = () => elenco.replaceChildren(...orari.filter(o=>o.modo==="spento" || modi.some(m=>m.id===o.modo)).map(o=>{
      const b = el("div","","all-sensore"), riga = el("div","","azioni"), ora = el("input"), modo = scelte([...modi.map(m=>[m.id,"Inserisci "+(m.nome||"(senza nome)")]),["spento","Disinserisci"]]);
      ora.type = "time"; ora.value = o.ora; ora.onchange = () => {o.ora = ora.value}; modo.value = o.modo; modo.onchange = () => {o.modo = modo.value};
      riga.append(ora, modo, bottone("✕","rosso",()=>{orari.splice(orari.indexOf(o),1); disegnaOrari()}));
      const giorni = el("div","","giorni");
      GIORNI.forEach((nome,k)=>{const t = bottone(nome, o.giorni.includes(k)?"giallo":"", ()=>{o.giorni = o.giorni.includes(k) ? o.giorni.filter(x=>x!==k) : [...o.giorni,k]; disegnaOrari()}); giorni.append(t)});
      b.append(riga, giorni); return b;
    }));
    disegnaOrari();
    ro.append(elenco, bottone("+ Aggiungi orario","",()=>{orari.push({ora:"23:00", modo:(modi[1]||modi[0]).id, giorni:[0,1,2,3,4,5,6]}); disegnaOrari()}),
      el("div","Gli orari inseriscono e disinseriscono da soli, senza PIN.","muto"));
    const fine = el("div","","azioni all-salva"), esito = el("span","","muto");
    const rp = riquadro("PIN dell'allarme"), comandi = el("div","","azioni");
    rp.id = "al-pin";
    rp.append(el("div", st.ha_pin ? "PIN impostato. Serve per disinserire, anche dallo schermo HDMI, e per salvare queste impostazioni."
      : "Nessun PIN: chi usa il pannello può disinserire. Dallo schermo HDMI si può solo inserire, se non lo permetti qui sotto.","muto"));
    if(!st.ha_pin){
      const [riga,senza] = spunta("Disinserisci dallo schermo anche senza PIN","",st.senza_pin), g = el("div","","associa-lista");
      senza.onchange = async () => {if(!await chiama("/api/schermo/senza-pin",{senza_pin:senza.checked})) senza.checked = !senza.checked; else st.senza_pin = senza.checked};
      g.append(riga); rp.append(g);
    }
    rp.append(comandi);
    fine.append(bottone("Salva allarme","giallo grande-tasto",async()=>{
      let pin = "";
      if(st.ha_pin){pin = await chiediPin("Salva"); if(pin===null) return}
      if(await chiama("/api/allarme/configura",{pin:pin, totale:modi[0].sensori, parziali:modi.slice(1), uscita:Number(uscita.value),
          entrata:Number(entrata.value), sirena:sirena.value, minuti:Number(minuti.value), luci:[...luci], avviso:avviso,
          orari:orari.filter(o=>o.modo==="spento" || modi.some(m=>m.id===o.modo))})){ esito.textContent = "✓ Salvato"; leggi() }
    }), esito);
    comandi.append(bottone(st.ha_pin?"Cambia PIN":"Imposta PIN","",async()=>{
      let pin = "";
      if(st.ha_pin){pin = await chiediPin("PIN attuale"); if(pin===null) return}
      const nuovo = await chiediPin("Nuovo PIN (4-8 cifre, vuoto per toglierlo)"); if(nuovo===null) return;
      if(await chiama("/api/allarme/pin",{pin:pin, nuovo:nuovo})){fatta = ""; leggi()}
    }));
    conf.append(fine, el("div","Non è un antifurto certificato: senza corrente si ferma e il segnale Zigbee può essere disturbato.","muto"));
  };
  const leggi = async () => {
    const j = await fetch("/api/allarme",{cache:"no-store"}).then(x=>x.json()).catch(()=>null);
    if(!j || !radice.isConnected) return;
    st = j; stato();
    const impronta = JSON.stringify([j.sensori.map(s=>[s.id,s.nome]), j.uscite, j.ha_pin]);
    if(impronta!==fatta){fatta = impronta; modulo()}     // non si ridisegna mentre si sta scegliendo
  };
  leggi();
  const giro = setInterval(()=>{ if(!radice.isConnected){clearInterval(giro); return} leggi() }, 1000);
}
// la conferma del movimento e la stessa dell'ingranaggio del sensore: vale anche per le automazioni
function confermaSensore(id){
  const b = el("div","","modulo"), base = "/api/dispositivi/"+encodeURIComponent(id)+"/impostazioni";
  const rileggi = () => fetch(base).then(x=>x.json()).then(j=>{
    b.replaceChildren(...j.voci.filter(v=>v.dp.startsWith("conferma")).map(v=>{
      const s = scelte(v.opzioni); s.value = String(v.valore);
      s.onchange = async () => {
        const x = await invia(base,{dp:v.dp, valore:s.value}).catch(()=>null);
        if(!x || !x.ok){avvisa("Non salvato","Riprova."); return rileggi()}
        const r = await x.json(); await rileggi(); if(r.messaggio) avvisa("Attenzione", r.messaggio);
      };
      return campo(v.nome, s);
    }));
  }).catch(()=>{});
  rileggi(); return b;
}
function paginaAutomazioni(){
  inModifica = compila = annullaModifica = null;
  const tutti = dati.dispositivi;
  const sensori = tutti.filter(d=>d.condizioni.length).map(d=>[d.id,d.nome,d.id]);
  const bersagli = [];
  for(const d of tutti) for(const i of d.interruttori)
    bersagli.push(["dispositivo|"+d.id+"|"+i.dp, d.nome+(d.interruttori.length>1?" ("+(i.etichetta || i.nome.replace("switch_","presa "))+")":""), d.id]);
  for(const s of scenari || []) bersagli.push(["scenario|"+s.id+"|", "Scenario app: "+s.nome]);
  // termostati e valvole che si possono impostare a una temperatura
  const term = dati.termostato || {zone:[]};
  const stanzeTerm = term.zone.filter(z=>!z.libera);
  const nomeDi = id => (tutti.find(d=>d.id===id)||{nome:"valvola"}).nome;
  const sceltaStanze = term.centralizzato ? [["casa","Casa","tutto l'impianto"]]
    : stanzeTerm.map(z=>[z.id, z.nome, z.testine.length ? "valvole: "+z.testine.map(nomeDi).join(", ") : ""]);
  const valvoleSole = tutti.filter(d=>d.testina && !stanzeTerm.some(z=>z.testine.includes(d.id) || z.rele.some(r=>r.id===d.id)));
  if(sceltaStanze.length || valvoleSole.length) bersagli.push(["temperatura||","Imposta temperatura (termostati e valvole)"]);
  bersagli.push(["telegram||","Solo un messaggio Telegram"]);
  const h = el("h2","Nuova "); h.append(el("span","automazione","giallo"));
  const f = el("div","","riquadro"); f.id = "modulo"; f.style.marginTop = "0";
  {
    const nome = el("input"); nome.placeholder = "Es. Porta aperta";
    const sensore = sensori.length ? scelteStanze(sensori) : el("select"), cosa = el("select"), quando = el("select");
    sensore.prepend(Object.assign(el("option","☀ Alba e tramonto"),{value:"sole"})); sensore.selectedIndex = sensori.length ? 1 : 0;
    const infoSole = el("div","","muto");
    const soglia = el("input"); soglia.type = "number"; soglia.step = "any";
    const campoSoglia = campo("Valore",soglia);
    const riempi = (s,voci) => s.replaceChildren(...voci.map(([v,t])=>{const o=el("option",t); o.value=v; return o}));
    const oraSole = [["0","In quel momento"],["prima","Un po' prima"],["dopo","Un po' dopo"]];
    const voci = () => sensore.value==="sole" ? [["alba","Alba"],["tramonto","Tramonto"]].map(([dp,nome])=>({dp, nome, tipo:"sole", opzioni:oraSole}))
      : (tutti.find(d=>d.id===sensore.value)||{condizioni:[]}).condizioni;
    const conSoglia = () => {      // il campo sotto serve per un valore, oppure per i minuti prima o dopo il sole
      const v = voci().find(x=>x.dp===cosa.value); if(!v) return;
      if(v.tipo==="sole"){campoSoglia.hidden = quando.value==="0"; campoSoglia.firstChild.textContent = "Quanti minuti"; soglia.min = 0; soglia.step = 1}
      else {campoSoglia.hidden = v.tipo!=="numero"; soglia.removeAttribute("min"); soglia.step = "any"}
    };
    quando.onchange = conSoglia;
    const scegliCosa = () => {
      const v = voci().find(x=>x.dp===cosa.value); if(!v) return;
      riempi(quando, v.opzioni);
      conSoglia();
      if(v.tipo==="numero") campoSoglia.firstChild.textContent = "Valore ("+v.unita+") · ora "+v.ora;
    };
    sensore.onchange = () => {
      const delSole = sensore.value==="sole", s = dati.sole;
      riempi(cosa, voci().map(v=>[v.dp,v.nome])); if(delSole){cosa.value = "tramonto"; soglia.value = ""} scegliCosa();
      etichettaSensore.textContent = delSole ? "Quando" : "Quando il dispositivo";
      etichettaCosa.textContent = delSole ? "Alba o tramonto" : "Controlla";
      etichettaQuando.textContent = delSole ? "In che momento" : "Succede che";
      campoRitardo.hidden = delSole; infoSole.hidden = !delSole;
      infoSole.textContent = s ? "Oggi"+(s.nome?" a "+s.nome:"")+": alba "+s.alba+" · tramonto "+s.tramonto : "Prima scegli la città in Impostazioni, Data e ora.";
    };
    cosa.onchange = scegliCosa;
    const ritardo = el("input"); ritardo.type="number"; ritardo.min=0; ritardo.value=0;
    const campoSensore = campo("Quando il dispositivo",sensore), campoCosa = campo("Controlla",cosa), campoQuando = campo("Succede che",quando), campoRitardo = campo("Aspetta (secondi)",ritardo);
    const etichettaSensore = campoSensore.firstChild, etichettaCosa = campoCosa.firstChild, etichettaQuando = campoQuando.firstChild;
    sensore.onchange();
    const avvisami = scelte([["0","No"],["1","Sì"]]);
    const messaggio = el("input"); messaggio.maxLength = 500; messaggio.placeholder = "Lascia vuoto per il testo automatico";
    const campoAvviso = campo("Avvisami anche su Telegram",avvisami), campoMessaggio = campo("Messaggio Telegram",messaggio);
    const righe = el("div"), piu = bottone("+ Aggiungi un'altra azione","",()=>nuovaRiga()); piu.style.marginBottom = "14px";
    const adatta = () => {
      const tutte = [...righe.children];
      const conTelegram = tutte.some(x=>x.bersaglio.value.startsWith("telegram"));
      for(const x of tutte){
        x.campoAzione.hidden = !x.bersaglio.value.startsWith("dispositivo");
        x.campoGradi.hidden = x.quali.hidden = !x.bersaglio.value.startsWith("temperatura");
        x.togli.hidden = tutte.length===1;
      }
      piu.disabled = tutte.length>=10;
      campoAvviso.hidden = conTelegram;
      campoMessaggio.hidden = !conTelegram && avvisami.value!=="1";
    };
    function nuovaRiga(){
      const x = el("div","","modulo rigazione");
      x.bersaglio = scelteStanze(bersagli); x.azione = scelte([["1","Accendi"],["0","Spegni"]]);
      x.campoAzione = campo("Azione",x.azione); x.togli = bottone("✕","rosso",()=>{x.remove(); adatta()});
      x.togli.title = "Togli questa azione";
      x.gradi = el("input"); x.gradi.type = "number"; x.gradi.min = 5; x.gradi.max = 30; x.gradi.step = 0.5; x.gradi.value = 20;
      x.campoGradi = campo("Gradi",x.gradi);
      x.quali = el("div","","quali-gradi"); x.spunte = [];
      const gruppo = (titolo, voci, campoDati) => {
        if(!voci.length) return;
        x.quali.append(el("b",titolo));
        for(const [id,nome,sotto] of voci){
          const l = el("label","","scelta-d"), i = el("input"), t = el("span",nome); i.type = "checkbox";
          if(sotto) t.append(el("small",sotto));
          l.append(i,t); x.quali.append(l); x.spunte.push({i:i, id:id, dove:campoDati, nome:nome});
        }
      };
      gruppo("Termostati da impostare", sceltaStanze, "stanze");
      gruppo("Valvole fuori dalle stanze (non accendono la caldaia)", valvoleSole.map(d=>[d.id,d.nome,""]), "valvole");
      x.append(campo(righe.children.length ? "E poi" : "Cosa fare",x.bersaglio), x.campoAzione, x.campoGradi, x.togli, x.quali);
      x.bersaglio.onchange = adatta; righe.append(x); adatta();
      return x;
    }
    avvisami.onchange = adatta; nuovaRiga();
    const g = el("div","","modulo"), g2 = el("div","","modulo");
    g.append(campo("Nome",nome), campoSensore, campoCosa, campoQuando, campoSoglia, campoRitardo);
    g2.append(campoAvviso, campoMessaggio);
    const salva = el("button","Salva automazione","btn giallo"); salva.style.marginTop = "16px";
    salva.onclick = async () => {
      const fare = [...righe.children];
      if(fare.some(x=>!x.bersaglio.value)){avvisa("Non salvata","Scegli cosa fare in tutte le righe."); return}
      const azioni = fare.map(x=>{
        const [tipo,id,dp] = x.bersaglio.value.split("|"), a = {tipo:tipo, bersaglio:id, dp_azione:dp, acceso:x.azione.value==="1"};
        if(tipo==="temperatura"){
          a.gradi = parseFloat(x.gradi.value) || 0;
          for(const k of ["stanze","valvole"]) a[k] = x.spunte.filter(y=>y.dove===k && y.i.checked).map(y=>y.id);
        }
        return a;
      });
      const delSole = sensore.value==="sole";
      if(!campoSoglia.hidden && soglia.value===""){avvisa("Non salvata", delSole ? "Scrivi quanti minuti prima o dopo." : "Scrivi il valore di soglia."); return}
      const minuti = delSole && quando.value!=="0" ? Math.abs(Math.round(Number(soglia.value)))*(quando.value==="prima"?-1:1) : 0;
      const r = await invia("/api/automazioni",{id:inModifica||"", nome:nome.value, sensore:sensore.value, dp:cosa.value, condizione:quando.value,
        soglia:delSole ? minuti : campoSoglia.hidden?null:parseFloat(soglia.value),
        ritardo:delSole ? 0 : parseInt(ritardo.value)||0, azioni:azioni,
        avvisa:!azioni.some(a=>a.tipo==="telegram") && avvisami.value==="1", messaggio:messaggio.value});
      if(!r.ok){const j = await r.json().catch(()=>({})); avvisa("Non salvata", typeof j.detail==="string"?j.detail:"Dati non validi"); return}
      annullaModifica();      // modulo di nuovo vuoto, pronto per la prossima
    };
    const annulla = bottone("Annulla","",()=>annullaModifica()); annulla.style.margin = "16px 0 0 10px"; annulla.hidden = true;
    const titolo = (a,b) => {h.replaceChildren(a, el("span",b,"giallo"))};
    annullaModifica = () => {
      inModifica = null; annulla.hidden = true; salva.textContent = "Salva automazione"; titolo("Nuova ","automazione");
      nome.value = messaggio.value = soglia.value = ""; ritardo.value = 0; avvisami.value = "0";
      righe.replaceChildren(); nuovaRiga();
      sensore.selectedIndex = sensori.length ? 1 : 0; sensore.onchange();
      elencoRegole();
    };
    compila = r => {
      annullaModifica();
      const c = r.cond || {tipo:"contatto", valore:r.aperto!==false}, fatte = r.azioni || [r.azione], manca = [];
      const metti = (s,v,che) => {s.value = v; if(s.value!==v){s.selectedIndex = -1; manca.push(che)}};
      inModifica = r.id; nome.value = r.nome;
      metti(sensore, r.sensore, "il dispositivo"); sensore.onchange();
      metti(cosa, c.dp||"", "cosa controllare"); scegliCosa();
      metti(quando, c.tipo==="sole" ? (!c.scarto?"0":c.scarto<0?"prima":"dopo") : c.tipo==="numero" ? c.op : c.tipo==="testo"||c.tipo==="tasto" ? c.valore : c.valore?"1":"0", "la condizione");
      soglia.value = c.tipo==="numero" ? c.valore : c.tipo==="sole" && c.scarto ? Math.abs(c.scarto) : "";
      if(c.tipo==="sole") conSoglia();
      ritardo.value = r.ritardo||0;
      righe.replaceChildren();
      for(const a of fatte){
        const x = nuovaRiga();
        metti(x.bersaglio, a.tipo==="dispositivo" ? "dispositivo|"+a.id+"|"+a.dp : a.tipo==="scenario" ? "scenario|"+a.id+"|" : a.tipo==="temperatura" ? "temperatura||" : "telegram||", "una delle cose da fare");
        if(a.tipo==="temperatura"){
          x.gradi.value = a.gradi;
          const scelti = [...a.stanze, ...a.valvole];
          for(const y of x.spunte) y.i.checked = scelti.includes(y.id);
          if(scelti.some(id=>!x.spunte.some(y=>y.id===id))) manca.push("una delle stanze o valvole");
        }
        x.azione.value = a.acceso===false ? "0" : "1";
      }
      const testo = r.messaggio||"", coda = testo.slice(r.nome.length+2);
      const automatico = testo.startsWith(r.nome+": ") && r.descrizione.startsWith("Quando "+coda);
      avvisami.value = testo && !fatte.some(a=>a.tipo==="telegram") ? "1" : "0";
      messaggio.value = automatico ? "" : testo;      // vuoto = il testo si aggiorna da solo
      adatta();
      salva.textContent = "Salva modifiche"; annulla.hidden = false; titolo("Modifica ","automazione");
      elencoRegole();
      h.scrollIntoView({behavior:"smooth"});
      if(manca.length) avvisa("Controlla", "Ora non è disponibile "+manca.join(", ")+". Scegli di nuovo, oppure premi Annulla e riprova tra poco.");
    };
    f.append(g,infoSole,righe,piu,g2,salva,annulla); $("#vista").append(h,f);
    if(daScenario){        // arrivati dal tasto della pagina Scenari
      const s = daScenario; daScenario = null;
      sensore.value = "sole"; sensore.onchange(); nome.value = s.nome.slice(0,40);
      const x = righe.firstElementChild; x.bersaglio.value = "scenario|"+s.id+"|"; adatta();
    }
  }
  const l = el("div"); l.id = "regole"; $("#vista").append(l);
  elencoRegole();
}

// "23/12 20:33:53 · eseguita · Telegram inviato" diventa una targhetta breve
function esitoRegola(u){
  if(!u) return ["Mai eseguita","no"];
  const m = u.match(/^([0-9][0-9][/][0-9][0-9]) ([0-9][0-9]:[0-9][0-9]):[0-9][0-9] · (.*)$/);
  if(!m) return ["Disattivata","no",u];
  const oggi = new Date(), due = n => String(n).padStart(2,"0");
  const quando = m[1]===due(oggi.getDate())+"/"+due(oggi.getMonth()+1) ? "oggi "+m[2] : m[1]+" "+m[2];
  const bene = m[3].startsWith("eseguita") && !m[3].includes("Telegram: ");
  return bene ? ["Eseguita "+quando,"si"] : ["Errore "+quando,"ko",m[3]];
}

function elencoRegole(){
  const l = $("#regole"); if(!l) return;
  l.replaceChildren(...dati.automazioni.map(r=>{
    const riga = el("div","","regola"+(r.id===inModifica?" modificando":"")), testo = el("div","","scritte"), tasti = el("div","","azioni");
    const testa = el("div","","capo"), pezzi = el("div","","pezzi"), [scritta, classe, motivo] = esitoRegola(r.ultima);
    testa.append(el("div",r.nome,"nome"), el("span",scritta,"stato-d "+classe));
    const pezzo = (icona, t, classe) => {const s = el("span","","pezzo "+classe); s.append(el("span",icona,"segno"), t); return s};
    pezzi.append(pezzo("⚡", r.quando, "quando"), el("span","➜","freccia"));
    for(const a of r.fa) pezzi.append(pezzo({accendi:"●",spegni:"○",scenario:"▶",temperatura:"♨",telegram:"✉"}[a.tipo], a.testo, a.tipo));
    const ora = el("div", (r.ritardo ? "Dopo "+r.ritardo+(r.ritardo===1?" secondo":" secondi")+" · " : "")+(r.cond && r.cond.tipo==="sole" ? "Oggi " : r.cond && r.cond.tipo==="tasto" ? "Ultima pressione: " : "Ora: ")+(/^[A-Z]+$/.test(r.valore_ora) ? r.valore_ora.toLowerCase() : r.valore_ora), "muto");
    if(r.ultimo_dato) ora.title = "Ultimo dato dal gateway alle "+r.ultimo_dato;
    testo.append(testa, pezzi, ora);
    if(motivo) testo.append(el("div",motivo,"nota"));
    for(const [t,c,classe] of [["Prova","prova",""],["Modifica","modifica",""],["Elimina","elimina","rosso"]]){
      const b = el("button",t,"btn "+classe);
      b.onclick = async () => {
        if(c==="modifica"){if(compila) compila(r); return}
        if(c==="elimina" && !await finestrella({titolo:"Elimina automazione", pericolo:true, ok:"Elimina", testo:"Eliminare l'automazione "+r.nome+"?"})) return;
        if(c==="elimina" && r.id===inModifica) annullaModifica();
        invia("/api/automazioni/"+r.id+"/"+c);
      };
      tasti.append(b);
    }
    const leva = el("button","","leva"+(r.attiva?" on":""));
    leva.setAttribute("role","switch"); leva.setAttribute("aria-checked",r.attiva);
    leva.append(el("i"), el("span",r.attiva?"Attiva":"Disattivata"));
    leva.onclick = () => {leva.disabled = true; invia("/api/automazioni/"+r.id+"/attiva")};
    tasti.prepend(leva);
    riga.append(testo,tasti); return riga;
  }));
}

// ------- screensaver del touchscreen: ogni scelta si salva subito, come il resto di Aspetto
function riquadroScreensaver(){
  const box = el("div"); box.id = "salvaschermo"; box.append(el("div","Controllo...","riquadro"));
  caricaScreensaver(box); return box;
}
async function caricaScreensaver(box){
  let v;
  try{const r = await fetch("/api/screensaver"); if(!r.ok) throw 0; v = await r.json()}
  catch(e){box.replaceChildren(el("div","Non riesco a leggere le impostazioni dello screensaver.","riquadro")); return}
  const c = v.conf, r = el("div","","riquadro");
  const esito = el("div","","muto"); esito.setAttribute("aria-live","polite");
  const fermo = scelte([["orologio","Mostra lo screensaver"],["prima","Torna alla prima pagina"],["gira","Cambia pagina da solo"],["resta","Resta dov'è"]]); fermo.value = c.fermo;
  const tempo = n => n<60 ? n+" secondi" : n===60 ? "1 minuto" : n/60+" minuti";
  const secondi = scelte([15,30,60,120,300,600].map(n=>[String(n), tempo(n)])); secondi.value = String(c.secondi);
  const ogni = scelte([10,30,60,300,900].map(n=>[String(n), tempo(n)])); ogni.value = String(c.foto_ogni);
  const spunta = (testo, segnata) => {const l = el("label","","scelta-d"), s = el("input"); s.type = "checkbox"; s.checked = segnata; l.append(s, el("span",testo)); return [l,s]};
  const [lOra, conOra] = spunta("Ora e giorno sopra le foto", c.foto_ora), [lGradi, conGradi] = spunta("Temperature sopra le foto", c.foto_temp);
  const [lNotte, notte] = spunta("Schermo nero di notte", c.notte);
  const orario = valore => {const i = el("input"); i.type = "time"; i.value = valore; return i};
  const dalle = orario(c.dalle), alle = orario(c.alle);
  let saver = c.saver;
  // prima quelli scelti, nell'ordine in cui compaiono sul monitor, poi gli altri
  const posto = new Map(c.sensori.map((id,n)=>[id,n])), lista = el("div","","sv-sensori");
  const inOrdine = () => [...lista.children].map(r=>sensori.find(x=>x[2]===r)).filter(x=>x && x[1].checked);
  const sensori = [...v.sensori].sort((a,b)=>(posto.get(a.id)??99)-(posto.get(b.id)??99)).map(x=>{
    const [l,s] = spunta(x.auto+(x.temp===null ? "" : " · "+x.temp.toFixed(1).replace(".",",")+"°"), c.sensori.includes(x.id));
    if(x.nome!==x.auto) l.lastChild.append(el("small",x.nome));
    const testo = el("input"); testo.type = "text"; testo.maxLength = 30; testo.placeholder = x.auto; testo.value = (c.nomi||{})[x.id]||"";
    testo.setAttribute("aria-label","Nome sullo schermo di "+x.nome);
    const scritto = campo("Nome sullo schermo",testo), riga = el("div","","sv-sensore");
    const presa = lineette(x.nome, riga, "sv-sensore", ()=>{mostra(); salva()});
    riga.append(presa, l, scritto);
    // chi viene spuntato va in coda agli scelti; chi viene tolto scende subito sotto di loro
    s.addEventListener("change",()=>{
      const ultimo = inOrdine().map(y=>y[2]).filter(r=>r!==riga).pop();
      if(ultimo) ultimo.after(riga); else lista.prepend(riga);
    });
    return [x.id,s,riga,testo,scritto,presa];
  });
  // le stanze dello screensaver "Orologio e termostati": quali, in che ordine, cosa fa il tocco
  const elencoStanze = el("div","","sv-stanze"), cambiate = {};
  let ordineToccato = c.stanze!==null;
  const postoStanza = new Map(v.scelte.map((id,n)=>[id,n]));
  const stanze = [...v.stanze].sort((a,b)=>(postoStanza.get(a.id)??99)-(postoStanza.get(b.id)??99)).map(x=>{
    const [l,s] = spunta(x.nome+(x.temp===null ? "" : " · "+x.temp.toFixed(1).replace(".",",")+"°"), v.scelte.includes(x.id));
    const riga = el("div","","sv-stanza"), comandi = el("div","","sv-scelte"), t = Object.assign({}, x.tocco);
    const presa = lineette(x.nome, riga, "sv-stanza", ()=>{ordineToccato = true; salva()});
    const cambia = () => {cambiate[x.id] = {azione:t.azione, gradi:t.gradi, minuti:t.minuti, scenario:t.scenario ? t.scenario.id : ""}; disegna(); salva()};
    const gruppoTasti = (voci, chiave) => {
      const g = el("div","","seg");
      for(const [valore,nome] of voci){
        const b = el("button",nome, t[chiave]===valore ? "si" : ""); b.type = "button"; b.setAttribute("aria-pressed", t[chiave]===valore);
        b.onclick = () => {t[chiave] = valore; cambia()}; g.append(b);
      }
      return g;
    };
    const disegna = () => {
      comandi.replaceChildren(gruppoTasti([...(x.puo_scaldare ? [["scalda","Scalda"]] : []),["scenario","Scenario"],["niente","Niente"]], "azione"));
      if(t.azione==="scalda"){
        const g = el("div","","sv-gradi");
        const passo = d => () => {t.gradi = Math.min(30,Math.max(5,t.gradi+d)); cambia()};
        const meno = bottone("−","",passo(-.5)), piu = bottone("+","",passo(.5));
        meno.setAttribute("aria-label","Meno gradi per "+x.nome); piu.setAttribute("aria-label","Più gradi per "+x.nome);
        g.append(meno, el("b",gradi(t.gradi)), piu);
        comandi.append(g, gruppoTasti([[30,"30 min"],[60,"1 ora"],[120,"2 ore"],[0,"Fino al programma"]], "minuti"));
      }else if(t.azione==="scenario"){
        const elenco = v.scenari.slice();
        if(t.scenario && !elenco.some(y=>y.id===t.scenario.id)) elenco.push(t.scenario);
        if(elenco.length){
          const sel = scelte([["","Scegli lo scenario"], ...elenco.map(y=>[y.id,y.nome])]); sel.value = t.scenario ? t.scenario.id : "";
          sel.setAttribute("aria-label","Scenario per "+x.nome);
          sel.onchange = e => {e.stopPropagation(); t.scenario = elenco.find(y=>y.id===sel.value)||null; cambia()};
          comandi.append(sel);
        }
        if(!v.scenari.length) comandi.append(bottone("Leggi gli scenari da Tuya","",async()=>{
          esito.textContent = "Leggo gli scenari...";
          const r = await fetch("/api/scenari-tuya"), j = await r.json().catch(()=>({}));
          if(!r.ok || !j.scenari || !j.scenari.length){esito.textContent = typeof j.detail==="string" ? j.detail : "Nessuno scenario «Tocca per eseguire» trovato"; return}
          caricaScreensaver(box);
        }));
      }else comandi.append(el("span", x.puo_scaldare ? "Mostra solo temperatura e umidità" : "Solo temperatura: per scaldare associa relè o valvole in Termostato","muto"));
    };
    disegna();
    riga.append(presa, l, comandi);
    s.addEventListener("change",e=>{
      e.stopPropagation();
      if(s.checked && stanze.filter(y=>y[1].checked).length>v.massime_stanze){
        s.checked = false; esito.textContent = "Al massimo "+v.massime_stanze+" stanze sullo schermo"; return;
      }
      ordineToccato = true; salva(); mostra();
    });
    return [x.id,s,riga,presa];
  });
  elencoStanze.append(...stanze.map(x=>x[2]));
  const stanzeInOrdine = () => [...elencoStanze.children].map(r=>stanze.find(x=>x[2]===r)).filter(x=>x && x[1].checked).map(x=>x[0]);

  const salva = async () => {
    const scelti = inOrdine().map(x=>x[0]);
    const nomi = Object.fromEntries(sensori.filter(x=>x[3].value.trim()).map(x=>[x[0],x[3].value]));
    const risposta = await invia("/api/screensaver",{fermo:fermo.value, secondi:Number(secondi.value), saver:saver, sensori:scelti, nomi:nomi, foto_ogni:Number(ogni.value),
      foto_ora:conOra.checked, foto_temp:conGradi.checked, notte:notte.checked, dalle:dalle.value||"23:00", alle:alle.value||"07:00",
      stanze: ordineToccato && !v.centralizzato ? stanzeInOrdine() : null, tocco: cambiate});
    if(!risposta.ok){const j = await risposta.json().catch(()=>({})); esito.textContent = typeof j.detail==="string" ? j.detail : "Non salvato"; return}
    esito.textContent = "Salvato. Lo schermo si aggiorna in pochi secondi.";
  };
  const gruppo = (...x) => {const g = el("div","","associa-lista"); g.append(...x); return g};
  const campi = (...x) => {const g = el("div","","modulo"); g.append(...x); return g};
  const tipi = el("div","","temi"), bottoni = {};
  for(const [chiave,nome,dentro] of [["nero","Schermo nero",[]],["orologio","Orologio e giorno",["21:30"]],["temperature","Orologio e temperature",["21:30","21° 19°"]],["termostati","Orologio e termostati",["21:30","18° 19°"]],["foto","Cornice di foto",[]]]){
    const b = el("button","","tema"); b.type = "button";
    const a = el("div","","anteprima sv sv-"+chiave); for(const t of dentro) a.append(el("span",t));
    b.append(a, el("span",nome));
    b.onclick = () => {saver = chiave; mostra(); salva()};
    bottoni[chiave] = b; tipi.append(b);
  }
  const blocco = (titolo, ...x) => {const g = el("div"); g.append(el("div",titolo,"sotto-titolo"), ...x); return g};
  const cosa = blocco("Cosa si vede", tipi);
  lista.append(...sensori.map(x=>x[2]));
  const quali = sensori.length ? blocco("Quali temperature (al massimo 12)", el("div","Trascina le tre lineette per scegliere in che ordine compaiono sullo schermo.","muto sv-come"), lista)
    : blocco("Quali temperature (al massimo 12)", el("div","Non ci sono ancora sensori di temperatura.","muto"));
  const griglia = el("div","","foto-griglia"), conta = el("div","","muto"), stato = el("div","","muto"); stato.setAttribute("aria-live","polite");
  let foto = v.foto;
  const disegnaFoto = () => {
    conta.textContent = foto.length ? foto.length+(foto.length===1 ? " foto" : " foto")+" (al massimo "+v.massime+")" : "Nessuna foto: finché non ne carichi resta l'orologio.";
    griglia.replaceChildren(...foto.map(n=>{
      const f = el("div","","foto-una"), i = el("img"); i.src = "/api/foto/"+n; i.alt = ""; i.loading = "lazy";
      const x = bottone("✕","",async()=>{if((await invia("/api/foto/elimina",{nome:n})).ok){foto = foto.filter(y=>y!==n); disegnaFoto()}});
      x.setAttribute("aria-label","Elimina questa foto"); f.append(i,x); return f;
    }));
  };
  const file = el("input"); file.type = "file"; file.accept = "image/*"; file.multiple = true; file.hidden = true;
  const carica = bottone("Carica foto","giallo",()=>file.click());
  file.onchange = async e => {
    e.stopPropagation();
    const scelte_ = [...file.files]; let fatte = 0, errore = ""; carica.disabled = true;
    for(const [n,f] of scelte_.entries()){
      stato.textContent = "Carico "+(n+1)+" di "+scelte_.length+"...";
      try{
        const risposta = await fetch("/api/foto",{method:"POST", headers:{"X-Casa":"1","Content-Type":"image/jpeg"}, body:await rimpicciolisci(f)});
        const j = await risposta.json().catch(()=>({}));
        if(!risposta.ok){errore = typeof j.detail==="string" ? j.detail : "Caricamento non riuscito"; break}
        foto.push(j.nome); fatte++; disegnaFoto();
      }catch(x){errore = "Non riesco a leggere "+f.name+" (usa foto JPEG o PNG)"}
    }
    carica.disabled = false; file.value = "";
    stato.textContent = errore || (fatte===1 ? "1 foto caricata." : fatte+" foto caricate.");
  };
  const cornice = blocco("Le foto della cornice", conta, griglia, carica, file, stato, campi(campo("Cambia foto ogni",ogni)), gruppo(lOra, lGradi));
  const attesa = campi(campo("Cosa fa",fermo), campo("Dopo quanto tempo",secondi));
  const notturno = campi(campo("Nero dalle",dalle), campo("Alle",alle));
  const leStanze = blocco("Le stanze sullo schermo (al massimo "+v.massime_stanze+")",
    el("div", !stanze.length ? "Non ci sono ancora sensori di temperatura." : v.centralizzato ? "Il termostato è in Centralizzato: sullo schermo c'è la sola scheda Casa."
      : "Spunta quelle da mostrare e trascina le tre lineette per l'ordine. Toccando una stanza si accende, toccandola di nuovo si spegne.","muto sv-come"), elencoStanze);
  const mostra = () => {
    const sv = fermo.value==="orologio";
    leStanze.hidden = !sv || saver!=="termostati";
    for(const x of stanze){x[1].disabled = v.centralizzato; x[3].style.visibility = x[1].checked && !v.centralizzato ? "" : "hidden"}
    secondi.parentElement.hidden = fermo.value==="resta";
    cosa.hidden = !sv; cornice.hidden = !sv || saver!=="foto";
    quali.hidden = !sv || !(saver==="temperature" || saver==="foto" && conGradi.checked);
    notturno.hidden = !notte.checked;
    for(const x of sensori){x[4].hidden = !x[1].checked; x[5].style.visibility = x[1].checked ? "" : "hidden"}
    for(const [k,b] of Object.entries(bottoni)){b.classList.toggle("att",k===saver); b.setAttribute("aria-pressed",k===saver)}
  };
  r.onchange = e => {if(e.target===file) return; mostra(); salva()};
  r.append(el("h3","Quando nessuno tocca lo schermo"), attesa, cosa, cornice, quali, leStanze, gruppo(lNotte), notturno, esito);
  mostra(); disegnaFoto();
  box.replaceChildren(r);
  if(!v.installato) box.prepend(el("p","Vale per il monitor touch collegato alla Raspberry (Impostazioni, Uscita video).","muto"));
}
// la foto si rimpicciolisce qui, prima di spedirla: la Raspberry non deve faticare
async function rimpicciolisci(f){
  let img;
  try{ img = await createImageBitmap(f,{imageOrientation:"from-image"}) }
  catch(e){
    img = await new Promise((ok,no)=>{const i = new Image(), u = URL.createObjectURL(f); i.onload = ()=>{URL.revokeObjectURL(u); ok(i)}; i.onerror = no; i.src = u});
  }
  const k = Math.min(1, 1920/img.width, 1080/img.height), tela = el("canvas");
  tela.width = Math.max(1,Math.round(img.width*k)); tela.height = Math.max(1,Math.round(img.height*k));
  const g = tela.getContext("2d"); g.fillStyle = "#000"; g.fillRect(0,0,tela.width,tela.height); g.drawImage(img,0,0,tela.width,tela.height);
  return new Promise((ok,no)=>tela.toBlob(b=>b?ok(b):no(new Error("foto")),"image/jpeg",.85));
}
function paginaAspetto(){
  const h = el("h2","Tema "); h.append(el("span","pannello","giallo"));
  // sul monitor (dalla rotellina) la pagina ha il tema del monitor: quello del pannello resta scritto a parte
  const dati_ = document.documentElement.dataset, g = el("div","","temi"), att = dati_.temaPannello || dati_.tema || "scuro";
  for(const [chiave,nome,fondo,riquadro,bordo] of [["scuro","Scuro","#090c10","#151b25","#f8c51c"],["chiaro","Chiaro","#eceae4","#fbfaf7","#d8d4c6"]]){
    const b = el("button","","tema"+(att===chiave?" att":""));
    const a = el("div","","anteprima"); a.style.background = fondo;
    for(let n=0;n<3;n++){const q = el("i"); q.style.background = riquadro; q.style.borderColor = bordo; a.append(q)}
    b.append(a, el("span",nome+(att===chiave?" · in uso":"")));
    b.onclick = () => {
      if(dati_.temaPannello) dati_.temaPannello = chiave; else dati_.tema = chiave;
      salvaAspetto("tema",chiave);
      disegna();
    };
    g.append(b);
  }
  const hm = el("h2","Tema "); hm.append(el("span","monitor","giallo"));
  const gm = el("div","","temi"), attm = dati_.temaMonitor || "scuro";
  for(const [chiave,nome,fondo,riquadro,tasto] of [["scuro","Scuro","linear-gradient(180deg,#22325a,#0a0f1c)","#1c2844","#ffc857"],["chiaro","Chiaro","#eceae4","#fbfaf7","#f0b90d"]]){
    const b = el("button","","tema"+(attm===chiave?" att":"")); b.type = "button"; b.dataset.monitor = chiave;
    const a = el("div","","anteprima mini-monitor"); a.style.background = fondo;
    for(let n=0;n<3;n++){const q = el("i"); q.style.background = riquadro; q.style.borderColor = "transparent"; q.style.borderTopColor = n===0 ? tasto : "transparent"; a.append(q)}
    b.append(a, el("span",nome+(attm===chiave?" · in uso":"")));
    b.onclick = async () => {
      const r = await invia("/api/schermo/tema",{tema:chiave});
      if(!r.ok){avvisa("Non salvato","Riprova tra poco."); return}
      dati_.temaMonitor = chiave; if(dati_.temaPannello) dati_.tema = chiave;
      disegna();
    };
    gm.append(b);
  }
  const ht = el("h2","Stile "); ht.append(el("span","termostato","giallo"));
  const spiega = el("div","Cambia solo il disegno delle schede: comandi e orari restano gli stessi. Vale per l'app, il telefono e il computer; il monitor resta com'è.","muto"); spiega.style.marginBottom = "12px";
  const gt = el("div","","temi stili-termo"), inUso = dati_.termo || "attuale";
  const prova = {id:"prova", nome:"prova", temp:18.4, umidita:48, obiettivo:21, scalda:true, fiamma:true, segue:true, attuatori:[], modo:"programma",
    giorno:[[0,17],[390,21],[510,18],[1020,21],[1350,17]], storico:[[0,16.8],[360,16.1],[540,19.5],[840,17.8]]};
  for(const [chiave,nome] of STILI_TERMO){
    const b = el("button","","tema stile-termo"+(inUso===chiave?" att":"")); b.type = "button"; b.dataset.stile = chiave; b.setAttribute("aria-pressed", inUso===chiave);
    const a = el("div","","anteprima-termo"+(chiave==="attuale"?"":" zona st st-"+chiave)); a.setAttribute("aria-hidden","true"); a.append(manopola(prova, chiave));
    b.append(a, el("span",nome+(inUso===chiave?" · in uso":"")));
    b.onclick = () => {dati_.termo = chiave; salvaAspetto("termo",chiave); $("#vista").replaceChildren(); disegna()};
    gt.append(b);
  }
  const h2 = el("h2","Forma "); h2.append(el("span","schede","giallo"));
  const forme = el("div","","temi"), scelta = stileScheda();
  for(const [chiave,nome] of Object.entries(STILI)){
    const b = el("button","","tema"+(scelta===chiave?" att":""));
    const a = el("div","","anteprima f-"+chiave);
    for(let n=0;n<(chiave==="righe"?4:3);n++) a.append(el("i"));
    b.append(a, el("span",nome+(scelta===chiave?" · in uso":"")));
    b.onclick = () => {
      document.documentElement.dataset.schede = chiave;
      salvaAspetto("schede",chiave);
      disegna();
    };
    forme.append(b);
  }
  const hs = el("h2","Screensaver "); hs.append(el("span","touchscreen","giallo"));
  const riga = el("div","","per-riga per-riga-monitor");
  riga.append(el("span","Stanze del termostato per riga sul monitor"), sceltaColonne(dati_.colonneMonitor || "4", async v=>{
    const r = await invia("/api/schermo/colonne",{colonne:v});
    if(!r.ok){avvisa("Non salvato","Riprova tra poco."); return}
    dati_.colonneMonitor = v; if(dati_.temaPannello) dati_.colonne = v;
  }));
  $("#vista").append(hs, riquadroScreensaver(), h,g,ht,spiega,gt,hm,gm,riga,h2,forme);
  paginaIcone();
  $("#vista").append(riquadroVociMenu());
}

function paginaIcone(){
  const h = el("h2","Icone "); h.append(el("span","aperture","giallo"));
  $("#vista").append(h);
  for(const [tipo,[,plurale]] of Object.entries(NOMI_APERTURA)){
    const r = el("div","","riquadro"), t = el("div","","icone");
    const scelta = +(document.documentElement.dataset["icona_"+tipo] || 1);
    for(let n=1;n<=4;n++){
      const b = el("button","","icona"+(scelta===n?" att":""));
      b.type = "button"; b.setAttribute("aria-pressed",scelta===n); b.setAttribute("aria-label",plurale+", disegno "+n);
      for(const aperto of [false,true]){
        const x = el("span"); x.innerHTML = disegnoApertura(tipo,n,aperto,44);
        x.append(el("small",aperto?"aperto":"chiuso")); b.append(x);
      }
      b.append(el("b",n+(scelta===n?" · in uso":"")));
      b.onclick = () => {
        document.documentElement.dataset["icona_"+tipo] = n;
        salvaAspetto("icona_"+tipo,String(n));
        $("#vista").replaceChildren(); disegna();
      };
      t.append(b);
    }
    r.append(el("h3",plurale), t); $("#vista").append(r);
  }
  const sensori = dati ? dati.dispositivi.filter(d=>d.contatto!==null) : [];
  const r = el("div","","riquadro");
  r.append(el("h3","I tuoi sensori di apertura"), el("div",sensori.length?"Scegli cosa apre ciascuno: userà l'icona di quel gruppo.":"Nessun sensore di apertura per ora.","muto"));
  for(const d of sensori){
    const s = scelte(Object.entries(NOMI_APERTURA).map(([k,v])=>[k,v[0]])), x = el("div","","modulo");
    s.value = d.apertura;
    s.onchange = async () => {
      const risposta = await invia("/api/apertura",{id:d.id, tipo:s.value});
      if(!risposta.ok){avvisa("Non salvato","Riprova tra qualche secondo."); return}
      d.apertura = s.value; s.blur(); await aggiorna();
    };
    x.append(campo(d.nome,s)); r.append(x);
  }
  $("#vista").append(r);
}

// ------- Impostazioni e configurazione guidata
let cloudInfo = null, passo = 0;
const PASSI = [
  ["Crea il progetto su Tuya", [
    "Apri iot.tuya.com da un computer e registrati (o accedi).",
    "Nel menu a sinistra: Cloud, poi Development, poi Create Cloud Project.",
    "Scrivi un nome. In Industry e in Development Method scegli Smart Home.",
    "In Data Center scegli Central Europe (per chi vive in Italia), poi Create."]],
  ["Attiva le API", [
    "Apri il progetto e vai nella scheda Service API, poi Go to Authorize.",
    "Aggiungi: IoT Core e Authorization Token Management (se non ci sono già).",
    "Aggiungi: Smart Home Basic Service.",
    "Aggiungi: Smart Home Scene Linkage (può comparire come [Deprecate]): serve per gli scenari.",
    "Se IoT Core risulta scaduto, rinnova la prova da Cloud, Cloud Services, IoT Core."]],
  ["Collega la tua app", [
    "Nel progetto apri la scheda Devices, poi Link App Account.",
    "Premi Add App Account: compare un codice QR.",
    "Sul telefono apri l'app Tuya Smart o Smart Life, vai in Profilo e tocca l'icona di scansione in alto a destra.",
    "Inquadra il QR e conferma. I dispositivi compaiono nella scheda Devices."]],
  ["Copia le credenziali", [
    "Nella scheda Overview del progetto trovi Access ID (Client ID) e Access Secret (Client Secret).",
    "Copiali qui sotto e premi Collega."]]
];
async function caricaCloud(){
  try{cloudInfo = await (await fetch("/api/configura")).json()}catch(e){return}
  if(pagina==="impostazioni"){$("#vista").replaceChildren(); disegna()}
}
function vaiA(p){pagina = p; if(IMPOSTA.includes(p)) sottoAperto = true; $("#vista").replaceChildren(); disegna()}
function bottone(testo, classe, azione){const b=el("button",testo,"btn "+classe); b.type="button"; b.onclick=azione; return b}

function mostraNome(nome){
  const logo = $(".logo"), parole = nome.split(" "), ultima = parole.pop();
  logo.dataset.nome = nome; document.title = nome;
  logo.replaceChildren(parole.join(" ")+" ", el("span",ultima,"giallo"));
}
const TESTI = {normale:"Normale", medio:"Medio", grande:"Grande"};
function riquadroTesto(){
  const r = el("div","","riquadro"), t = el("div","","azioni");
  const scelta = document.documentElement.dataset.testo || "medio";
  r.append(el("h3","Grandezza dei caratteri"), el("div","La scelta resta salvata e vale per tutti i tuoi dispositivi."));
  for(const [chiave,nome] of Object.entries(TESTI)){
    const b = bottone(nome, scelta===chiave?"giallo":"", ()=>{
      document.documentElement.dataset.testo = chiave;
      salvaAspetto("testo",chiave);
      r.replaceWith(riquadroTesto());
    });
    b.setAttribute("aria-pressed",scelta===chiave);
    t.append(b);
  }
  r.append(t); return r;
}
function riquadroTelegram(){
  const r = el("div","","riquadro");
  r.append(el("h3","Avvisi Telegram"));
  const stato = el("div","Controllo..."), lista = el("ol");
  for(const v of ["In Telegram apri @BotFather, scrivi /newbot e segui le domande: alla fine ti dà il token.",
                  "Apri il tuo nuovo bot e mandagli un messaggio qualsiasi (per esempio ciao).",
                  "Incolla qui il token, premi Trova chat ID, poi Salva e Prova."]) lista.append(el("li",v));
  const token = el("input"); token.type = "password"; token.autocomplete = "off";
  const chat = el("input"); chat.autocomplete = "off";
  const campi = el("div","","modulo"); campi.append(campo("Token del bot",token), campo("Chat ID",chat));
  const carica = async () => {
    try{
      const j = await (await fetch("/api/telegram")).json();
      stato.textContent = j.configurato ? "Configurato. Per tenere il token attuale lascia vuoto il campo." : "Non ancora configurato.";
      token.placeholder = j.configurato ? "salvato" : ""; if(!chat.value) chat.value = j.chat;
    }catch(e){stato.textContent = "Sistema non raggiungibile"}
  };
  const chiama = async (url, corpo) => {
    const x = await invia(url,corpo), j = await x.json().catch(()=>({}));
    if(!x.ok){avvisa("Telegram", typeof j.detail==="string"?j.detail:"Errore"); return null}
    return j;
  };
  const semplice = async (url, corpo) => {const j = await chiama(url,corpo); if(j){await avvisa("Telegram",j.messaggio); token.value = ""; carica()}};
  const t = el("div","","azioni");
  t.append(bottone("Trova chat ID","",async()=>{
      const j = await chiama("/api/telegram/trova",{token:token.value});
      if(!j) return;
      if(!j.chat.length) return avvisa("Nessuna chat","Manda prima un messaggio al bot da Telegram, poi riprova.");
      chat.value = j.chat.map(c=>c.id).join(", ");
      avvisa("Trovato", j.chat.map(c=>c.nome+": "+c.id).join(" · ")+". Ora premi Salva.");
    }),
    bottone("Salva","giallo",()=>semplice("/api/telegram",{token:token.value,chat:chat.value})),
    bottone("Prova","",()=>semplice("/api/telegram/prova")),
    bottone("Scollega","",async()=>{
      if(!await finestrella({titolo:"Scollega Telegram", pericolo:true, ok:"Scollega", testo:"Cancellare token e chat ID salvati?"})) return;
      chat.value = ""; semplice("/api/telegram/rimuovi");
    }));
  r.append(stato, lista, campi, t); carica();
  return r;
}
const attendi = ms => new Promise(f=>setTimeout(f,ms));
function riquadroAggiornamento(){
  const r = el("div","","riquadro");
  r.append(el("h3","Aggiornamento"));
  const stato = el("div"), novita = el("div","","novita"), t = el("div","","azioni");
  let info = null, mostrata = "";     // mostrata: la versione di cui si vedono gia le novita
  const TIPI = {nuovo:"Nuovo", migliorato:"Migliorato", corretto:"Corretto"};
  const trovato = i => {
    scrivi("✔ Aggiornamento trovato: versione "+i.nuova+". Installa!", true);
    const righe = (i.novita||[]).map(n=>{
      const r = el("div","","nov-riga"); r.append(el("span",TIPI[n.tipo],"nov-tipo nov-"+n.tipo), el("span",n.testo)); return r;
    });
    if(righe.length) novita.replaceChildren(el("b","Cosa cambia"), ...righe);
    mostrata = i.nuova;
  };
  const niente = testo => {novita.replaceChildren(); mostrata = ""; scrivi(testo)};
  // l'aggiornamento trovato deve saltare all'occhio: scritta verde in riquadro e bottone Installa verde
  const scrivi = (testo, trovata) => {
    stato.textContent = testo;
    stato.classList.toggle("agg-trovato", !!trovata);
    installa.classList.toggle("verde-pieno", !!trovata);
    installa.classList.toggle("giallo", !trovata);
  };
  const gira = (b, testo) => {b.disabled = true; b.replaceChildren(el("span","","gira"), testo)};
  const installa = bottone("Installa e riavvia","giallo",async()=>{
    info = await fetch("/api/aggiornamento?cerca=1",{cache:"no-store"}).then(x=>x.json()).catch(()=>null);
    if(!info || !info.nuova){niente(info ? info.rete || "Nessuna versione più nuova della "+info.attuale+"." : "Sistema non raggiungibile"); return}
    // chi preme subito "Installa" vede prima cosa cambia; al secondo tocco si installa
    if(info.novita && info.novita.length && mostrata!==info.nuova){trovato(info); return}
    if(!await finestrella({titolo:"Aggiornamento", ok:"Installa",
        testo:"Installare la versione "+info.nuova+" al posto della "+info.attuale+"? Il pannello si riavvia."})) return;
    cerca.disabled = true; gira(installa,"Installo...");
    scrivi("Controllo il file nuovo, sul sistema può volerci un minuto...");
    const fine = testo => {installa.replaceChildren("Installa e riavvia"); installa.disabled = false; cerca.disabled = false; scrivi(testo)};
    let j = {};
    try{
      const x = await invia("/api/aggiornamento/installa"); j = await x.json().catch(()=>({}));
      if(!x.ok){fine("Non installato."); avvisa("Non installato", j.detail || "Errore"); return}
    }catch(e){fine("Sistema non raggiungibile"); return}
    scrivi("Installata la "+j.versione+". Riavvio in corso, la pagina si ricarica da sola...");
    for(let n=0;n<60;n++){
      await attendi(2000);
      try{const v = await (await fetch("/api/aggiornamento")).json(); if(v.attuale===j.versione){location.reload(); return}}catch(e){}
    }
    fine("Il pannello non risponde: controlla il sistema con PuTTY.");
  });
  const cerca = bottone("Cerca aggiornamento","",async()=>{
    gira(cerca,"Sto cercando...");
    niente("Sto cercando l'aggiornamento su GitHub...");
    try{
      [info] = await Promise.all([fetch("/api/aggiornamento?cerca=1",{cache:"no-store"}).then(x=>x.json()), attendi(1200)]);
      if(info.nuova) trovato(info);
      else niente(info.rete || "Hai già l'ultima versione, la "+info.attuale+".");
    }catch(e){niente("Sistema non raggiungibile")}
    cerca.replaceChildren("Cerca aggiornamento"); cerca.disabled = false;
  });
  stato.textContent = "Versione in uso: __VERSIONE__.";
  t.append(cerca, installa);
  r.append(stato,novita,t);
  return r;
}
function daAbilitare(){
  const r = el("div","","riquadro");
  r.append(el("h3","Prima abilita queste impostazioni"), el("div","Si fa una volta sola. In PuTTY scrivi:"),
    el("pre","cd /home/admin && sudo bash abilita-sistema.sh"));
  return r;
}
async function chiedi(url, corpo, titolo){
  try{
    const x = await invia(url, corpo), j = await x.json().catch(()=>({}));
    if(!x.ok) avvisa(titolo, typeof j.detail==="string"?j.detail:"Errore");
    return x.ok;
  }catch(e){avvisa(titolo,"Sistema non raggiungibile"); return false}
}

const ICONE_RETE = {
  pi:'<rect x="6" y="12" width="36" height="24" rx="3"/><rect x="17" y="19" width="12" height="10"/><path d="M11 12V8M17 12V8M23 12V8M29 12V8M36 19h6M36 28h6"/>',
  router:'<rect x="6" y="27" width="36" height="13" rx="3"/><path d="M13 33.5h.5M20 33.5h.5M34 27V12M27 14c3.5-4 10.500-4 14 0M30.500 18c2-2 5-2 7 0"/>',
  cavo:'<path d="M14 8h20v18h-5v6H19v-6h-5ZM19 8v7M24 8v7M29 8v7M24 32v9"/>',
  wifi:'<path d="M6 18c10-10 26-10 36 0M12 25c7-7 17-7 24 0M18 32c3.500-3.500 8.500-3.500 12 0M24 39h.1"/>'
};
function icona(nome){
  const s = SVG("svg",{viewBox:"0 0 48 48",class:"ic-rete","aria-hidden":"true"}); s.innerHTML = ICONE_RETE[nome]; return s;
}
function maschera_di(n){return [0,1,2,3].map(i=>256-Math.pow(2,8-Math.max(0,Math.min(8,n-i*8)))).join(".")}
function tessera(titolo, valore){
  const t = el("div","","tessera"); t.append(el("small",titolo), el("b",valore||"—")); return t;
}
function nodo(nome, titolo, sotto){
  const x = el("div","","nodo"); x.append(icona(nome), el("b",titolo), el("span",sotto)); return x;
}

async function paginaRete(){
  if($("#rete")) return;
  const radice = el("div"); radice.id = "rete"; $("#vista").append(radice);
  let n;
  try{n = await (await fetch("/api/rete")).json()}catch(e){radice.textContent = "Sistema non raggiungibile"; return}
  const wifi = n.interfaccia.startsWith("wl"), tipoRete = wifi?"Wi-Fi":"Ethernet";
  const ora = el("div","","riquadro"); ora.style.marginTop = "0";
  const testa = el("div","","capo"), chip = el("div","","azioni");
  chip.append(el("span", n.ip?"Collegata":"Non collegata", "stato-d "+(n.ip?"si":"ko")),
    el("span", n.metodo==="manual"?"IP statico":n.metodo==="auto"?"DHCP dinamico":"Tipo non letto", "stato-d no"));
  testa.append(el("h3",tipoRete+" · "+(n.interfaccia||"—")), chip);
  const via = el("div","","percorso"), filo = el("div","","filo");
  filo.append(icona(wifi?"wifi":"cavo"), el("span",n.velocita||tipoRete));
  via.append(nodo("pi",n.nome||"Raptor Hub",n.ip), filo, nodo("router","Router",n.gateway));
  const griglia = el("div","","tessere");
  griglia.append(tessera("Indirizzo IP",n.ip), tessera("Maschera di rete",n.ip?maschera_di(n.prefisso):""), tessera("Gateway",n.gateway),
    tessera("Server DNS",n.dns), tessera("Indirizzo MAC",n.mac), tessera("Nome in rete",n.nome));
  ora.append(testa, via, griglia);
  radice.append(ora);
  if(!n.abilitato){radice.append(daAbilitare()); return}
  if(n.in_attesa){
    const c = el("div","","riquadro"), t = el("div","","azioni");
    c.append(el("h3","Nuova rete da confermare"), el("div","Se la pagina funziona, conferma. Se non confermi entro 3 minuti torna la rete di prima."), t);
    t.append(bottone("Conferma","giallo",async()=>{if(await chiedi("/api/rete/conferma",null,"Rete")){avvisa("Rete","Confermata."); vaiA("rete")}}),
             bottone("Torna come prima","",async()=>{if(await chiedi("/api/rete/annulla",null,"Rete")) vaiA("impostazioni")}));
    radice.append(c); return;
  }
  const f = el("div","","riquadro");
  let tipo = n.metodo==="manual" ? "statico" : "dinamico";
  const ip = el("input"), maschera = scelte([["24","255.255.255.0"],["16","255.255.0.0"],["23","255.255.254.0"],["8","255.0.0.0"]]), gw = el("input"), dns = el("input");
  ip.value = n.ip; gw.value = n.gateway; dns.value = n.dns;
  if(![...maschera.options].some(o=>o.value===String(n.prefisso))){const o = el("option",maschera_di(n.prefisso)); o.value = String(n.prefisso); maschera.append(o)}
  maschera.value = String(n.prefisso);
  const scelta = el("div","","scelta-ip"), campi = el("div","","modulo"), nota = el("div","","muto");
  campi.append(campo("IP del sistema",ip), campo("Maschera",maschera), campo("Gateway (router)",gw), campo("DNS",dns));
  const tasti = [["dinamico","Dinamico (DHCP)","L'indirizzo lo assegna il router"],["statico","Statico (IP fisso)","L'indirizzo lo scrivi tu"]].map(([v,titolo,testo])=>{
    const b = el("button","","opzione"); b.type = "button"; b.dataset.v = v; b.append(el("b",titolo), el("span",testo));
    b.onclick = () => {tipo = v; adatta()}; scelta.append(b); return b;
  });
  const adatta = () => {
    for(const b of tasti){b.classList.toggle("on", b.dataset.v===tipo); b.setAttribute("aria-pressed", b.dataset.v===tipo)}
    campi.hidden = tipo!=="statico";
    nota.textContent = tipo==="statico" ? "Scegli un IP fuori dall'intervallo che il router assegna da solo."
      : "Per avere sempre lo stesso indirizzo puoi anche fissarlo nel router.";
  };
  adatta();
  const t = el("div","","azioni");
  t.append(bottone("Applica","giallo",async()=>{
    const nuovo = tipo==="statico" ? ip.value.trim() : "";
    const dove = nuovo ? "http://"+nuovo+":"+location.port : "l'indirizzo che darà il router";
    if(!await finestrella({titolo:"Cambia rete", pericolo:true, ok:"Applica",
        testo:"La connessione si interrompe per qualche secondo. Poi apri "+dove+", vai in Impostazioni, Rete e premi Conferma entro 3 minuti. Altrimenti torna tutto come prima."})) return;
    if(!await chiedi("/api/rete",{metodo:tipo, ip:ip.value, prefisso:parseInt(maschera.value), gateway:gw.value, dns:dns.value},"Rete")) return;
    radice.replaceChildren(el("div","Applico la nuova rete. Apri "+dove+" e conferma entro 3 minuti.","riquadro"));
    if(!nuovo || nuovo===n.ip) setTimeout(()=>{if(pagina==="rete") vaiA("rete")},12000);
    else setTimeout(()=>{location.href = dove},12000);
  }));
  f.append(el("h3","Come ottenere l'indirizzo"), scelta, campi, nota, t);
  radice.append(f);
}

let ticchettio = null;
async function paginaDataOra(){
  if($("#dataora")) return;
  const radice = el("div"); radice.id = "dataora"; $("#vista").append(radice);
  let o;
  try{o = await (await fetch("/api/ora")).json()}catch(e){radice.textContent = "Sistema non raggiungibile"; return}
  const fuso = o.zona || "Europe/Rome", scarto = o.epoca*1000 - Date.now();
  const a = el("div","","riquadro orologio"); a.style.marginTop = "0";
  const ore = el("div","","oragrande"), giorno = el("div","","giorno"), chip = el("div","","azioni");
  const batti = () => {
    const d = new Date(Date.now()+scarto);
    ore.textContent = d.toLocaleTimeString("it-IT",ore12({timeZone:fuso}));
    giorno.textContent = d.toLocaleDateString("it-IT",{timeZone:fuso, weekday:"long", day:"numeric", month:"long", year:"numeric"});
  };
  batti(); clearInterval(ticchettio);
  const formato = el("div","","azioni"), scelteOre = [["24","24 ore"],["12","12 ore (AM/PM)"]].map(([valore,nome])=>{
    const k = bottone(nome,"",()=>{
      document.documentElement.dataset.ore = valore; salvaAspetto("ore",valore);
      segna(); batti(); mostraOra(); vaiA("dataora");
    });
    k.dataset.v = valore; return k;
  });
  const segna = () => {for(const k of scelteOre) k.classList.toggle("giallo", k.dataset.v===(document.documentElement.dataset.ore||"24"))};
  segna(); formato.append(...scelteOre);
  ticchettio = setInterval(()=>{if(!ore.isConnected){clearInterval(ticchettio); return} batti()},1000);
  chip.append(el("span", o.sincronizzato?"Sincronizzato":"Non ancora sincronizzato", "stato-d "+(o.sincronizzato?"si":"ko")),
    el("span", o.all_avvio?"Parte da solo all'avvio":"All'avvio: non attivo", "stato-d "+(o.all_avvio?"si":"ko")));
  a.append(ore, giorno, chip);
  const griglia = el("div","","tessere");
  const quando = o.ultima ? new Date(o.ultima*1000).toLocaleString("it-IT",ore12({timeZone:fuso, day:"2-digit", month:"2-digit", hour:"2-digit", minute:"2-digit"})) : "";
  const intervallo = {0:"Automatica",15:"Ogni 15 minuti",30:"Ogni 30 minuti",60:"Ogni ora",360:"Ogni 6 ore"};
  griglia.append(tessera("Ultima sincronizzazione",quando), tessera("Frequenza",intervallo[o.ogni]||"Ogni "+o.ogni+" minuti"),
    tessera("Fuso orario",o.zona), tessera("Server NTP",o.server.split(" ").join(", ")));
  a.append(griglia);
  radice.append(a);
  const visto = el("div","","riquadro");
  visto.append(el("h3","Formato dell'orario"), formato);
  radice.append(visto, riquadroSole());
  if(!o.abilitato){radice.append(daAbilitare()); return}
  if(!o.aggiornato){
    const r = daAbilitare(); r.querySelector("h3").textContent = "Aggiorna lo script di sistema";
    r.querySelector("div").textContent = "Per scegliere ogni quanto sincronizzare, copia il nuovo abilita-sistema.sh in /home/admin e in PuTTY scrivi:";
    radice.append(r);
  }
  const f = el("div","","riquadro"), server = el("input"), zona = scelte(o.fusi.map(z=>[z,z])), campi = el("div","","modulo"), t = el("div","","azioni");
  const ogni = scelte([["0","Automatica (consigliata)"],["15","Ogni 15 minuti"],["30","Ogni 30 minuti"],["60","Ogni ora"],["360","Ogni 6 ore"]]);
  server.value = o.server || o.predefiniti; zona.value = fuso; ogni.value = String(o.ogni); ogni.disabled = !o.aggiornato;
  campi.append(campo("Aggiorna l'orario",ogni), campo("Fuso orario",zona), campo("Server NTP",server));
  const rileggi = () => setTimeout(()=>{if(pagina==="dataora") vaiA("dataora")},4000);
  t.append(bottone("Salva","giallo",async()=>{if(await chiedi("/api/ora",{server:server.value, zona:zona.value, ogni:parseInt(ogni.value)},"Data e ora")){avvisa("Data e ora","Salvato."); rileggi()}}),
    bottone("Sincronizza ora","",async()=>{if(await chiedi("/api/ora/sincronizza",null,"Data e ora")) rileggi()}),
    bottone("Usa INRIM","",()=>{server.value = o.predefiniti}));
  f.append(el("h3","Impostazioni"), campi,
    el("div","Automatica: è quella predefinita di Linux, parte da 32 secondi e si allunga fino a circa 34 minuti. A ogni riavvio, anche dopo un blackout, l'orario si sincronizza appena c'è la rete.","muto"), t);
  radice.append(f);
}

// alba e tramonto: serve solo sapere dove si trova la casa
function riquadroSole(){
  const r = el("div","","riquadro"), stato = el("div","Controllo...","sole-oggi"), m = el("div","","modulo"); r.id = "sole";
  const citta = scelte([["","Scegli la città..."]]), lat = el("input"), lon = el("input");
  for(const i of [lat,lon]){i.type = "number"; i.step = "0.01"}
  lat.placeholder = "Es. 41.90"; lon.placeholder = "Es. 12.50";
  const leggi = async () => {
    let j; try{ j = await (await fetch("/api/luogo",{cache:"no-store"})).json() }catch(e){return}
    if(citta.options.length<2) citta.append(...j.citta.map(n=>{const o = el("option",n); o.value = n; return o}), Object.assign(el("option","Altro: scrivo le coordinate"),{value:"*"}));
    const d = j.luogo;
    citta.value = !d ? "" : d.nome || "*"; if(d){lat.value = d.lat; lon.value = d.lon}
    stato.textContent = j.sole ? "Oggi"+(j.sole.nome?" a "+j.sole.nome:"")+": alba "+j.sole.alba+" · tramonto "+j.sole.tramonto : "Scegli la città per avere alba e tramonto.";
    mostra();
  };
  const coordinate = el("div","","modulo"); coordinate.append(campo("Latitudine",lat), campo("Longitudine",lon));
  const mostra = () => {coordinate.hidden = citta.value!=="*"};
  citta.onchange = mostra;
  const salva = bottone("Salva città","giallo",async()=>{
    const corpo = citta.value==="*" ? {lat: lat.value===""?null:Number(lat.value), lon: lon.value===""?null:Number(lon.value)} : {citta:citta.value};
    if(await chiedi("/api/luogo",corpo,"Alba e tramonto")) leggi();
  }); salva.style.marginTop = "12px";
  m.append(campo("Città (capoluogo più vicino)",citta));
  r.append(el("h3","Alba e tramonto"), stato, m, coordinate, salva,
    el("div","Li calcola la Raspberry dalla data e dalla posizione, anche senza internet. Servono per automazioni e scenari.","muto"));
  mostra(); leggi();
  return r;
}
function paginaNotifiche(){
  if($("#notifiche")) return;
  const radice = el("div"); radice.id = "notifiche";
  const r = riquadroTelegram(); r.style.marginTop = "0";
  radice.append(r, riquadroSuoneria(), riquadroEmail(), riquadroAvvisiAllarme(), riquadroAllarmi()); $("#vista").append(radice);
}
function riquadroSuoneria(){
  const r = el("div","","riquadro"), stato = el("div","Controllo..."), corpo = el("div"); r.id = "suoneria";
  r.append(el("h3","Allarme che suona sul telefono"), stato, corpo);
  const chiama = async (url, dati) => {
    try{
      const x = await invia(url,dati), j = await x.json().catch(()=>({}));
      if(!x.ok){await avvisa("Allarme che suona", typeof j.detail==="string"?j.detail:"Errore"); return null}
      return j;
    }catch(e){await avvisa("Allarme che suona","Sistema non raggiungibile"); return null}
  };
  const VIE = [["diretta","Solo Tailscale","L'allarme va dalla Raspberry all'app Raptor Hub, senza servizi esterni. Tailscale sul telefono deve restare sempre acceso."],
               ["app","ntfy + Tailscale (consigliata)","L'allarme arriva all'app Raptor Hub tramite il servizio ntfy, anche con Tailscale spento. Tailscale serve per disinserire da fuori."],
               ["ntfy","App ntfy","Come prima, con l'app gratuita ntfy. Utile per chi ha un iPhone."]];
  const PASSI = {
    diretta: ["Sul telefono installa l'app Raptor Hub (1.3 o successiva), aprila e consenti i permessi che chiede.",
              "In Android, nelle impostazioni della VPN, attiva «VPN sempre attiva» per Tailscale.",
              "Torna qui e premi Prova."],
    app: ["Sul telefono installa l'app Raptor Hub (1.3 o successiva), aprila e consenti i permessi che chiede.",
          "Se avevi l'app ntfy, togli il canale di casa: altrimenti il telefono suona due volte.",
          "Torna qui e premi Prova."],
    ntfy: ["Sul telefono Android installa l'app gratuita ntfy dal Play Store.",
           "Tocca «Apri in ntfy». In alternativa nell'app premi +, incolla il nome qui sotto e iscriviti.",
           "In ntfy, nel menu del canale, scegli «Abilita consegna istantanea» (se c'è).",
           "In ntfy, Impostazioni: attiva «Mantieni l'alert per le notifiche a priorità massima».",
           "Tieni ntfy aggiornata (versione 1.26 o successiva): così, disinserendo l'allarme, il telefono smette di suonare.",
           "Torna qui e premi Prova."]};
  const mostra = j => {
    corpo.replaceChildren();
    stato.textContent = j.attivo ? "Acceso: quando l'allarme scatta, il telefono suona." : "Spento. Il telefono può suonare come un allarme quando scatta.";
    const t = el("div","","azioni");
    if(!j.attivo){
      t.append(bottone("Attiva","giallo",async()=>{const n = await chiama("/api/ntfy",{attivo:true}); if(n) mostra(n)}));
      corpo.append(t); return;
    }
    const vie = el("div","","vie"); vie.setAttribute("role","radiogroup"); vie.setAttribute("aria-label","Come arriva l'allarme");
    for(const [via,titolo,spiega] of VIE){
      const b = el("button","","via"); b.type = "button"; b.dataset.via = via;
      b.setAttribute("role","radio"); b.setAttribute("aria-checked", j.via===via);
      b.append(el("b",titolo), el("span",spiega));
      b.onclick = async()=>{if(j.via===via) return; const n = await chiama("/api/ntfy",{attivo:true, via}); if(n) mostra(n)};
      vie.append(b);
    }
    const passi = el("ol"), conApp = j.via!=="ntfy";
    for(const v of PASSI[j.via]) passi.append(el("li",v));
    corpo.append(vie, passi);
    if(conApp) corpo.append(el("div", (j.telefoni ? "Telefoni con l'app collegati di recente: "+j.telefoni+"." : "Nessun telefono con l'app si è ancora collegato.")
      + " Dopo aver cambiato scelta, o spento e riacceso, apri una volta l'app su ogni telefono.","muto collegati"));
    const prova = bottone("Prova","",async()=>{
      if(!await chiama("/api/ntfy/prova")) return;
      if(await finestrella({titolo:"Il telefono sta suonando", ok:"Ferma la suoneria",
          testo: conApp ? "Premi per provare lo stop, lo stesso che parte quando disinserisci."
            : "Premi per provare lo stop, lo stesso che parte quando disinserisci. Se continua a suonare, aggiorna l'app ntfy (serve la versione 1.26 o successiva) e intanto chiudi la notifica sul telefono."}))
        await chiama("/api/ntfy/ferma",{});
    });
    const spegni = bottone("Spegni","",async()=>{const n = await chiama("/api/ntfy",{attivo:false}); if(n) mostra(n)});
    const cambia = bottone("Cambia nome","",async()=>{
      if(!await finestrella({titolo:"Cambia nome del canale", ok:"Cambia", testo: conApp
          ? "Il nome di adesso non riceverà più niente. L'app Raptor Hub prende quello nuovo da sola: aprila una volta."
          : "I telefoni iscritti al nome di adesso non riceveranno più niente: andranno iscritti a quello nuovo."})) return;
      const n = await chiama("/api/ntfy/nuovo"); if(n) mostra(n);
    });
    if(!conApp){
      const nome = el("input"); nome.readOnly = true; nome.value = j.nome; nome.id = "ntfy-nome";
      const campi = el("div","","modulo"); campi.append(campo("Nome segreto del canale",nome));
      const apri = el("a","Apri in ntfy","btn giallo"); apri.id = "ntfy-apri";
      apri.href = "ntfy://ntfy.sh/"+encodeURIComponent(j.nome)+"?display="+encodeURIComponent("Allarme casa");
      const copia = bottone("Copia il nome","",()=>{       // il pannello è in http: niente navigator.clipboard
        nome.focus(); nome.select(); nome.setSelectionRange(0,99);
        copia.textContent = document.execCommand("copy") ? "Copiato" : "Selezionato: copialo";
        setTimeout(()=>copia.textContent = "Copia il nome", 2500);
      });
      corpo.append(campi);
      t.append(apri, copia, prova, spegni, cambia);
      corpo.append(t, el("div","Non dare il nome a estranei: chi lo conosce può leggere gli avvisi. I messaggi passano dal servizio ntfy.sh e serve internet. Prova anche con il telefono in silenzioso o in «Non disturbare».","muto"));
      return;
    }
    t.append(prova, spegni);
    if(j.via==="app") t.append(cambia);
    corpo.append(t, el("div", (j.via==="app" ? "I messaggi passano dal servizio ntfy.sh e serve internet. " : "Nessun messaggio passa da servizi esterni. ")
      + "L'allarme suona con il volume della sveglia: controlla che non sia a zero.","muto"));
  };
  fetch("/api/ntfy").then(x=>x.json()).then(mostra).catch(()=>{stato.textContent = "Sistema non raggiungibile"});
  return r;
}
function riquadroEmail(){
  const r = el("div","","riquadro"), stato = el("div","Controllo...","muto"), aiuto = el("div","","muto"); r.id = "email";
  const chi = scelte([["gmail","Gmail"],["altro","Altro server"]]);
  const server = el("input"); server.autocomplete = "off";
  const porta = el("input"); porta.type = "number";
  const sic = scelte([["ssl","SSL (porta 465)"],["starttls","STARTTLS (porta 587)"]]);
  const utente = el("input"); utente.type = "email"; utente.autocomplete = "off";
  const password = el("input"); password.type = "password"; password.autocomplete = "new-password";
  const a = el("input"); a.autocomplete = "off";
  const ogni = scelte([["mai","Mai (solo quando premo il tasto)"],["giorno","Ogni giorno"],["settimana","Ogni lunedì"],["mese","Il primo del mese"]]);
  const campi = el("div","","modulo"), altri = [campo("Server di posta in uscita",server), campo("Porta",porta), campo("Sicurezza",sic)];
  campi.append(campo("La tua posta",chi), ...altri, campo("Indirizzo email",utente), campo("Password",password),
    campo("Manda a",a), campo("Riepilogo dei consumi",ogni));
  const mostra = () => {
    const g = chi.value==="gmail";
    for(const x of altri) x.hidden = g;
    if(g){server.value = "smtp.gmail.com"; porta.value = 465; sic.value = "ssl"}
    aiuto.textContent = g ? "Con Gmail non va la password normale: serve una «password per le app». Attiva la verifica in due passaggi, poi crea la password su myaccount.google.com/apppasswords."
      : "Server, porta e sicurezza li trovi nelle istruzioni del tuo fornitore di posta, alla voce «posta in uscita» (SMTP).";
  };
  chi.onchange = () => {if(chi.value==="altro"){server.value = ""; porta.value = 465} mostra()};
  sic.onchange = () => {porta.value = sic.value==="ssl" ? 465 : 587};
  utente.onchange = () => {if(!a.value) a.value = utente.value};
  const carica = async () => {
    try{
      const j = await (await fetch("/api/email")).json();
      stato.textContent = j.server ? "Configurata. Per tenere la password attuale lascia vuoto il campo." : "Non ancora configurata.";
      chi.value = !j.server || j.server==="smtp.gmail.com" ? "gmail" : "altro";
      server.value = j.server; porta.value = j.porta; sic.value = j.sicurezza; utente.value = j.utente; a.value = j.a; ogni.value = j.riepilogo;
      password.value = ""; password.placeholder = j.password_salvata ? "salvata" : ""; mostra();
    }catch(e){stato.textContent = "Sistema non raggiungibile"}
  };
  const semplice = async (url, corpo) => {
    const x = await invia(url,corpo), j = await x.json().catch(()=>({}));
    if(!x.ok){await avvisa("Email", typeof j.detail==="string"?j.detail:"Controlla i dati"); return false}
    await avvisa("Email", j.messaggio); return true;
  };
  const t = el("div","","azioni");
  t.append(bottone("Salva","giallo",async()=>{
      if(await semplice("/api/email",{server:server.value, porta:parseInt(porta.value)||0, sicurezza:sic.value, utente:utente.value, password:password.value, a:a.value, riepilogo:ogni.value})) carica();
    }),
    bottone("Prova","",()=>semplice("/api/email/prova")),
    bottone("Scollega","",async()=>{
      if(!await finestrella({titolo:"Scollega l'email", pericolo:true, ok:"Scollega", testo:"Cancellare l'indirizzo e la password salvati?"})) return;
      if(await semplice("/api/email/rimuovi")){utente.value = a.value = ""; carica()}
    }));
  r.append(el("h3","Email"), stato, aiuto, campi,
    el("div","Il riepilogo parte dalle 8 del mattino, con il file dei consumi allegato. Serve Internet.","muto"), t);
  carica();
  return r;
}

// ---------------- energia
const COLORI_PINZE = ["#1d9e75","#7f77dd","#e8850c","#378add","#d4537e","#ba7517"];
const PERIODI = [["giorno","Oggi"],["settimana","Settimana"],["mese","Mese"],["anno","Anno"]];
let vistaEnergia = {periodo:"giorno", indietro:0}, energiaUltima = null, energiaGiro = 0;
const inKwh = v => v.toLocaleString("it-IT",{maximumFractionDigits: v<10?2:1})+" kWh";
const inEuro = v => v.toLocaleString("it-IT",{style:"currency", currency:"EUR"});
const conCosto = (kwh, prezzo) => inKwh(kwh)+(prezzo ? " ("+inEuro(kwh*prezzo)+")" : "");
function paginaEnergia(){
  if($("#energia")) return;
  const radice = el("div"); radice.id = "energia";
  const vuoto = el("div","","riquadro en-vuoto"), pinze = el("div"); pinze.id = "pinze"; vuoto.hidden = true;
  const storico = el("div","","riquadro"); storico.id = "storico";
  const periodi = el("div","","azioni periodi"), giro = el("div","","en-giro"), disegno = el("div"), dettaglio = el("div","","en-dettaglio"), totali = el("div","","en-totali");
  const prima = bottone("◀","",()=>{vistaEnergia.indietro++; caricaEnergia()}), dopo = bottone("▶","",()=>{vistaEnergia.indietro--; caricaEnergia()});
  const titolo = el("b");
  prima.title = "Periodo precedente"; dopo.title = "Periodo successivo";
  prima.id = "en-prima"; dopo.id = "en-dopo"; titolo.id = "en-titolo"; disegno.id = "en-grafico"; dettaglio.id = "en-dettaglio"; totali.id = "en-totali"; periodi.id = "en-periodi";
  for(const [k,nome] of PERIODI){const b = bottone(nome,"",()=>{vistaEnergia = {periodo:k, indietro:0}; caricaEnergia()}); b.dataset.periodo = k; periodi.append(b)}
  giro.append(prima, titolo, dopo);
  storico.append(periodi, giro, disegno, dettaglio, totali);
  let largo = 0;
  new ResizeObserver(()=>{
    if(!disegno.isConnected || !disegno.clientWidth || disegno.clientWidth===largo) return;
    largo = disegno.clientWidth;
    if(energiaUltima && disegno.dataset.impronta) requestAnimationFrame(()=>{if(disegno.isConnected && $("#en-grafico")===disegno) disegnaEnergia(energiaUltima)});
  }).observe(disegno);
  const file = el("div","","riquadro"), stato = el("div","","muto"), t = el("div","","azioni"); file.id = "en-file"; stato.id = "en-recupero";
  const scarica = q => {location.href = "/api/energia/csv?periodo="+q+"&indietro="+vistaEnergia.indietro};
  t.append(bottone("⬇ Scarica il periodo","",()=>scarica(vistaEnergia.periodo)),
    bottone("⬇ Scarica tutto","",()=>scarica("tutto")),
    bottone("✉ Invia per email","",async()=>{
      if(!energiaUltima || !energiaUltima.email){avvisa("Email","Prima configura l'email in Impostazioni, Notifiche."); return}
      const x = await invia("/api/energia/email",vistaEnergia), j = await x.json().catch(()=>({}));
      avvisa("Email", x.ok ? j.messaggio : (typeof j.detail==="string" ? j.detail : "Invio non riuscito"));
    }),
    bottone("↻ Recupera dallo Shelly","",async()=>{
      const x = await invia("/api/energia/recupera"), j = await x.json().catch(()=>({}));
      if(!x.ok) avvisa("Storico", j.detail || "Errore"); else caricaEnergia();
    }));
  file.append(el("h3","File dei consumi"), el("div","Un'ora per riga, si apre con Excel.","muto"), t, stato);
  const costo = el("div","","riquadro"), prezzo = el("input"), prezzoFv = el("input"), m = el("div","","modulo"); costo.id = "en-costo";
  for(const i of [prezzo,prezzoFv]){i.type = "number"; i.step = "0.01"; i.min = "0"; i.placeholder = "vuoto = non mostrare gli euro"}
  prezzo.id = "en-prezzo"; prezzoFv.id = "en-prezzo-fv";
  m.append(campo("Energia consumata: prezzo al kWh (€)",prezzo), campo("Energia del fotovoltaico: valore al kWh (€)",prezzoFv));
  const tipi = el("div","","modulo"); tipi.id = "en-tipi";
  const salva = bottone("Salva prezzi","giallo",async()=>{
    const numero = i => i.value==="" ? null : Number(i.value);
    const x = await invia("/api/energia/prezzo",{prezzo: numero(prezzo), prezzo_fv: numero(prezzoFv)});
    if(!x.ok){const j = await x.json().catch(()=>({})); avvisa("Prezzo", typeof j.detail==="string"?j.detail:"Numero non valido")} else caricaEnergia();
  }); salva.style.marginTop = "12px";
  costo.append(el("h3","Prezzi e canali"), el("div","Che cosa misura ogni pinza?","muto"), tipi, m, salva);
  radice.append(vuoto, pinze, storico, file, costo); $("#vista").append(radice);
  const mio = ++energiaGiro;
  caricaEnergia(true);
  const orologio = setInterval(()=>{
    if(mio!==energiaGiro || !radice.isConnected){clearInterval(orologio); return}
    if(!document.hidden && !$("dialog[open]")) caricaEnergia();
  }, 5000);
}
async function caricaEnergia(primaVolta){
  const chiesto = {...vistaEnergia};
  let j;
  try{
    const x = await fetch("/api/energia?periodo="+chiesto.periodo+"&indietro="+chiesto.indietro,{cache:"no-store"});
    if(!x.ok) return; j = await x.json();
  }catch(e){return}
  const radice = $("#energia");
  if(!radice || chiesto.periodo!==vistaEnergia.periodo || chiesto.indietro!==vistaEnergia.indietro) return;
  energiaUltima = j;
  const [vuoto, pinze, storico, file, costo] = radice.children, ci = j.canali.length>0;
  vuoto.hidden = ci; storico.hidden = file.hidden = costo.hidden = !ci;
  vuoto.textContent = j.shelly ? "Non vedo ancora nessuna pinza: controlla che lo Shelly EM sia alimentato e raggiungibile."
    : "Qui vedi i consumi misurati con le pinze di uno Shelly EM. Aggiungilo dalla Dashboard e torna qui.";
  const carta = c => {
    const s = el("div","","en-pinza "+(c.fv?"fv":"cons")), testa = el("div","","en-testa"), punto = el("i"), matita = bottone("✎","",()=>rinominaPinza(c));
    punto.style.background = c.fv ? "var(--verde)" : "var(--rosso)"; matita.title = "Cambia il nome"; matita.classList.add("en-matita");
    testa.append(punto, el("b",c.nome), matita);
    const prezzo = c.fv ? j.prezzo_fv : j.prezzo, watt = c.fv ? Math.abs(c.watt) : c.watt;
    s.append(testa, el("div", c.fv ? "☀ Fotovoltaico, prodotti" : "Consumo", "en-tipo"+(c.fv?" fv":"")),
      el("div", c.muto ? "non risponde" : c.watt===null ? "—" : Math.round(watt).toLocaleString("it-IT")+" W", "en-watt"+(c.muto?" muto":"")));
    const tab = el("div","","en-tab"+(prezzo?"":" senza"));
    for(const [k,nome] of PERIODI){
      tab.append(el("span",nome,"muto"), el("b",inKwh(c.totali[k])));
      if(prezzo) tab.append(el("b",inEuro(c.totali[k]*prezzo),"en-euro"));
    }
    s.append(tab);
    if(!c.muto && !c.fv && c.watt<0) s.append(el("div","Valore negativo: la pinza è girata al contrario, oppure stai mandando corrente in rete.","muto"));
    return s;
  };
  // con un solo Shelly il riepilogo sta di fianco alle schede; con piu di uno ognuno ha il suo, sotto le sue
  const apparecchi = [...new Set(j.canali.map(c=>c.s))], solare = j.canali.some(c=>c.fv);
  pinze.classList.toggle("gruppi", apparecchi.length>1);
  if(apparecchi.length>1) pinze.replaceChildren(...apparecchi.map(id=>{
    const g = el("div","","en-gruppo"), suoi = j.canali.filter(c=>c.s===id);
    g.append(...suoi.map(carta), ...(solare ? [riepilogoEnergia(suoi)] : []));      // senza fotovoltaico non serve
    return g;
  }));
  else{
    const tutto = solare ? riepilogoEnergia(j.canali) : null; if(tutto) tutto.id = "en-riepilogo";
    pinze.replaceChildren(...j.canali.map(carta), ...(tutto ? [tutto] : []));
  }
  for(const b of $("#en-periodi").children) b.classList.toggle("giallo", b.dataset.periodo===chiesto.periodo);
  $("#en-titolo").textContent = j.grafico.titolo;
  $("#en-dopo").disabled = !chiesto.indietro;
  disegnaEnergia(j);
  $("#en-totali").replaceChildren(...j.canali.map((c,i)=>{
    const d = el("div"), punto = el("i"); punto.style.background = c.fv ? "var(--verde)" : "var(--rosso)";
    d.append(punto, c.nome+": "+conCosto(j.grafico.serie[i].reduce((a,b)=>a+b,0), c.fv?j.prezzo_fv:j.prezzo)); return d;
  }));
  $("#en-recupero").textContent = j.recupero.messaggio;
  if(primaVolta){ $("#en-prezzo").value = j.prezzo || ""; $("#en-prezzo-fv").value = j.prezzo_fv || "" }
  // le scelte dei canali si ridisegnano solo quando cambiano pinze, nomi o tipo
  const scelti = $("#en-tipi"), impronta = JSON.stringify(j.canali.map(c=>[c.k,c.nome,c.fv]));
  if(scelti.dataset.impronta!==impronta){
    scelti.dataset.impronta = impronta;
    scelti.replaceChildren(...j.canali.map(c=>{
      const s = scelte([["consumo","Consumo"],["fv","Fotovoltaico (produzione)"]]); s.value = c.fv ? "fv" : "consumo"; s.dataset.k = c.k;
      s.onchange = async()=>{
        const x = await invia("/api/energia/tipo",{k:c.k, tipo:s.value});
        if(!x.ok) avvisa("Non salvato","Riprova.");
        s.blur(); caricaEnergia();
      };
      return campo(c.nome, s);
    }));
  }
}
const STILI_GRAFICO = [["sopra","Sopra e sotto"],["colonne","Colonne"],["righe","Righe"]];
const conSegno = v => (v>0.0005?"+":v<-0.0005?"−":"")+Math.abs(v).toLocaleString("it-IT",{maximumFractionDigits: Math.abs(v)<10?2:1});
const breve = v => v.toLocaleString("it-IT",{maximumFractionDigits: v<10?1:0});
const somma = lista => lista.reduce((a,b)=>a+b,0);
// consumato e prodotto per ogni colonna del periodo, sommando i canali dello stesso tipo
function dueSerie(j){
  const uno = fv => j.grafico.etichette.map((_,i)=>somma(j.grafico.serie.filter((s,n)=>!!j.canali[n].fv===fv).map(s=>s[i])));
  return {cons:uno(false), prod:uno(true), fv:j.canali.some(c=>c.fv)};
}
function gruppi(j, d, stile){     // le colonne si raccolgono in pochi gruppi leggibili anche dal telefono
  const n = j.grafico.etichette.length, per = vistaEnergia.periodo;
  const passo = per==="giorno" ? (stile==="sopra"?1:3) : per==="mese" && stile==="colonne" ? 5 : 1;
  const fuori = [];
  for(let i=0;i<n;i+=passo){
    if(passo===5 && n-i<5 && fuori.length) { const u = fuori[fuori.length-1];      // gli ultimi giorni vanno nell'ultimo gruppo
      u.cons += somma(d.cons.slice(i)); u.prod += somma(d.prod.slice(i)); u.nome = u.da+"–"+n; u.lungo = "Giorni "+u.nome; break; }
    const fine = Math.min(n,i+passo), primo = j.grafico.etichette[i];
    const nome = per==="giorno" ? (passo>1 ? i+"–"+fine : primo) : passo>1 ? (i+1)+"–"+fine : primo;
    const lungo = per==="giorno" ? "Ore "+(passo>1?nome:primo+"–"+fine) : per==="mese" ? (passo>1?"Giorni ":"Giorno ")+nome : nome;
    fuori.push({nome, lungo, da:i+1, cons:somma(d.cons.slice(i,fine)), prod:somma(d.prod.slice(i,fine))});
  }
  return fuori;
}
function riquadriTotali(j, d){
  const conti = el("div","","en-conti"), box = el("div","","en-due"), c = somma(d.cons), p = somma(d.prod);
  const uno = (classe, titolo, testo, soldi) => {
    const x = el("div","","en-num "+classe), grande = el("strong"), pezzi = testo.split(" ");
    grande.append(pezzi[0]+" ", el("small",pezzi.slice(1).join(" "))); x.append(el("b",titolo), grande);
    if(soldi) x.append(el("span",soldi));
    return x;
  };
  box.append(uno("cons","▼ Consumati",inKwh(c), j.prezzo ? inEuro(c*j.prezzo) : ""));
  if(d.fv){
    box.append(uno("prod","▲ Prodotti",inKwh(p), j.prezzo_fv ? inEuro(p*j.prezzo_fv) : ""));
    const euro = p*j.prezzo_fv-c*j.prezzo;
    const x = uno("diff "+(p>=c?"prod":"cons"), "Differenza", conSegno(p-c)+" kWh",
      j.prezzo && j.prezzo_fv ? (euro>=0?"+":"−")+inEuro(Math.abs(euro)) : "");
    x.title = "Prodotti meno consumati: "+(p>=c ? "hai prodotto più di quanto hai consumato" : "hai consumato più di quanto hai prodotto");
    box.append(x);
  }
  conti.append(box);
  return conti;
}
function riepilogoEnergia(canali){     // oggi, settimana, mese e anno in un colpo d'occhio
  const r = el("div","","riquadro en-riepilogo"), t = el("div","","en-quadro");
  const usa = canali.some(x=>!x.fv), fa = canali.some(x=>x.fv), due = usa && fa;
  const n = v => v.toLocaleString("it-IT",{maximumFractionDigits: v<10?2:1});
  t.style.gridTemplateColumns = "auto repeat("+(due?3:1)+",minmax(0,1fr))";
  t.append(el("span","kWh","muto"), ...(usa?[el("b","Consumati","rosso")]:[]), ...(fa?[el("b","Prodotti","verde")]:[]), ...(due?[el("b","Differenza")]:[]));
  for(const [k,nome] of PERIODI){
    const c = somma(canali.filter(x=>!x.fv).map(x=>x.totali[k])), p = somma(canali.filter(x=>x.fv).map(x=>x.totali[k]));
    t.append(el("span",nome), ...(usa?[el("b",n(c),"rosso")]:[]), ...(fa?[el("b",n(p),"verde")]:[]), ...(due?[el("b",conSegno(p-c),p>=c?"verde":"rosso")]:[]));
  }
  r.append(el("h3", due?"Prodotto e consumato":usa?"Consumato":"Prodotto"), t);
  return r;
}
function disegnaEnergia(j){
  const box = $("#en-grafico"), stile = document.documentElement.dataset.grafico || "sopra";
  const L = Math.max(300, box.clientWidth||600);   // largo quanto la finestra
  const impronta = JSON.stringify([j.grafico, j.canali.map(c=>[c.nome,c.fv]), j.prezzo, j.prezzo_fv, stile, L, vistaEnergia.periodo]);
  if(box.dataset.impronta===impronta) return;       // uguale: non si ridisegna (e resta il dettaglio scelto)
  box.dataset.impronta = impronta;
  const d = dueSerie(j), elenco = gruppi(j, d, stile), dettaglio = $("#en-dettaglio");
  dettaglio.textContent = stile==="righe" ? "" : "Tocca una colonna per vedere i numeri.";
  const scelta = el("div","","azioni en-stili");
  for(const [k,nome] of STILI_GRAFICO){
    const b = bottone(nome, k===stile?"giallo":"", ()=>{
      if(k===stile) return;
      document.documentElement.dataset.grafico = k; disegnaEnergia(j); salvaAspetto("grafico",k);
    });
    b.dataset.stile = k; b.setAttribute("aria-pressed",k===stile); scelta.append(b);
  }
  const racconta = g => {
    const righe = [el("div",g.lungo), el("div","Consumati: "+conCosto(g.cons,j.prezzo),"rosso")];
    if(d.fv) righe.push(el("div","Prodotti: "+conCosto(g.prod,j.prezzo_fv),"verde"), el("div","Differenza: "+conSegno(g.prod-g.cons)+" kWh",g.prod>=g.cons?"verde":"rosso"));
    dettaglio.replaceChildren(...righe);
  };
  const pezzi = [riquadriTotali(j,d), scelta];
  if(stile==="righe"){
    const pieni = elenco.filter(g=>g.cons>0.0005 || g.prod>0.0005), piu = Math.max(0.001, ...pieni.map(g=>Math.max(g.cons,g.prod)));
    const tabella = el("div","","en-righe");
    for(const g of pieni){
      const r = el("div","","en-riga"+(d.fv?"":" solo")), barre = el("div");
      for(const [v,classe] of d.fv ? [[g.cons,"cons"],[g.prod,"prod"]] : [[g.cons,"cons"]]){
        const riga = el("div","","en-barra "+classe), barra = el("i");
        barra.style.width = "calc((100% - 46px) * "+(v/piu).toFixed(4)+")"; riga.append(barra, el("b",breve(v))); barre.append(riga);
      }
      r.append(el("span",g.nome), barre);
      if(d.fv) r.append(el("b",conSegno(g.prod-g.cons),"en-scarto "+(g.prod>=g.cons?"verde":"rosso")));
      tabella.append(r);
    }
    if(!pieni.length) tabella.append(el("div","Nessun dato in questo periodo.","muto"));
    else if(d.fv) tabella.prepend(el("div","a destra: la differenza","muto en-legenda"));
    pezzi.push(tabella);
  }else{
    const nodo = (tipo, attributi, testo) => {
      const e = document.createElementNS("http://www.w3.org/2000/svg", tipo);
      for(const [k,v] of Object.entries(attributi)) e.setAttribute(k,v);
      if(testo!==undefined) e.textContent = testo;
      return e;
    };
    const colonna = (svg,x,y,w,h,classe) => { if(h>0) svg.append(nodo("rect",{x, y, width:w, height:h, rx:Math.min(4,h/2,w/2), class:"en-col "+classe})) };
    const scritta = (svg,x,y,testo,classe="",ancora="middle") => svg.append(nodo("text",{x, y, "text-anchor":ancora, class:"en-scritta "+classe}, testo));
    const zona = (svg,g,x,y,w,h) => {const z = nodo("rect",{x, y, width:w, height:h, fill:"transparent", class:"en-zona"}); z.addEventListener("click",()=>racconta(g)); svg.append(z)};
    const piu = Math.max(0.001, ...elenco.map(g=>Math.max(g.cons,g.prod)));
    if(stile==="colonne"){
      // quante colonne per riga: tutte quelle che ci stanno comode nella larghezza
      const perRiga = [elenco.length,12,8,6].find(n=>n<=elenco.length && L/n>=62) || Math.min(6,elenco.length);
      for(let inizio=0; inizio<elenco.length; inizio+=perRiga){
        const riga = elenco.slice(inizio,inizio+perRiga), A = 196, base = 172, alto = 140;
        const svg = nodo("svg",{viewBox:"0 0 "+L+" "+A, width:"100%", role:"img", "aria-label":"Consumati e prodotti in kWh, "+j.grafico.titolo});
        const passo = L/perRiga, w = Math.min(48, passo*(d.fv?0.4:0.55));
        svg.append(nodo("line",{x1:0, x2:L, y1:base, y2:base, class:"en-base"}));
        riga.forEach((g,i)=>{
          const centro = passo*(i+0.5), hc = alto*g.cons/piu, hp = alto*g.prod/piu;
          const xc = d.fv ? centro-w-0.5 : centro-w/2;
          colonna(svg,xc,base-hc,w,hc,"cons");
          if(g.cons>=0.05) scritta(svg,xc+w/2,base-hc-4,breve(g.cons),"cons");
          if(d.fv){
            colonna(svg,centro+0.5,base-hp,w,hp,"prod");
            const vicine = g.cons>=0.05 && Math.abs(hc-hp)<12;
            if(g.prod>=0.05) scritta(svg,centro+0.5+w/2,base-Math.max(hp,vicine?hc:0)-(vicine?16:4),breve(g.prod),"prod");
          }
          scritta(svg,centro,A-6,g.nome);
          zona(svg,g,passo*i,0,passo,A);
        });
        pezzi.push(svg);
      }
    }else{
      const su = 24, mezzo = L>1100 ? 130 : 100, A = d.fv ? su+mezzo*2+26 : su+mezzo*1.6+26, zero = d.fv ? su+mezzo : A-26;
      const alto = d.fv ? mezzo-14 : mezzo*1.6-14;
      const base = Math.pow(10, Math.floor(Math.log10(piu))), tetto = [1,2,5,10].find(x=>x*base>=piu)*base;
      const sin = Math.max(28, tetto.toLocaleString("it-IT",{maximumFractionDigits:3}).length*7+8);
      const svg = nodo("svg",{viewBox:"0 0 "+L+" "+A, width:"100%", role:"img", "aria-label":"Consumati e prodotti in kWh, "+j.grafico.titolo});
      for(const segno of d.fv?[1,-1]:[1]) for(const q of [0.5,1]){
        const y = zero-segno*alto*q;
        svg.append(nodo("line",{x1:sin, x2:L, y1:y, y2:y, class:"en-griglia"}));
        scritta(svg,sin-4,y+4,(tetto*q).toLocaleString("it-IT",{maximumFractionDigits:3}),"","end");
      }
      const passo = (L-sin)/elenco.length, w = Math.max(3, Math.min(56,passo*0.72)), ogni = Math.ceil(elenco.length/(L<500?8:L<1100?16:32));
      elenco.forEach((g,i)=>{
        const x = sin+passo*i+(passo-w)/2, hc = alto*g.cons/tetto, hp = alto*g.prod/tetto;
        if(d.fv){ colonna(svg,x,zero-hp,w,hp,"prod"); colonna(svg,x,zero+1,w,hc,"cons") }
        else colonna(svg,x,zero-hc,w,hc,"cons");
        if(elenco.length<=12 && passo>=24){
          if(g.cons>=0.05) scritta(svg,x+w/2,d.fv?zero+hc+13:zero-hc-4,breve(g.cons),"cons");
          if(d.fv && g.prod>=0.05) scritta(svg,x+w/2,zero-hp-4,breve(g.prod),"prod");
        }
        if(i%ogni===0) scritta(svg,x+w/2,A-6,g.nome);
        zona(svg,g,sin+passo*i,0,passo,A-20);
      });
      svg.append(nodo("line",{x1:sin, x2:L, y1:zero, y2:zero, class:"en-base"}));
      scritta(svg,sin,12,"kWh","","start");
      if(d.fv){ scritta(svg,L,12,"☀ sopra: prodotti","prod","end"); scritta(svg,L,A-22,"sotto: consumati","cons","end") }
      pezzi.push(svg);
    }
  }
  box.replaceChildren(...pezzi);
}
async function rinominaPinza(c){
  const nome = el("input"); nome.maxLength = 30; nome.value = c.nome; nome.id = "en-nome";
  const m = el("div","","modulo"); m.append(campo("Nome",nome));
  if(!await finestrella({titolo:"Nome della pinza", ok:"Salva", extra:m, testo:"Per esempio: Lavatrice, Boiler, Casa. Vuoto = nome di partenza."})) return;
  const x = await invia("/api/energia/nome",{k:c.k, nome:nome.value});
  if(!x.ok){avvisa("Non salvato","Riprova."); return}
  caricaEnergia();
}
function riquadroAvvisiAllarme(){
  const r = el("div","","riquadro"), stato = el("div","Controllo...","muto"), lista = el("div","","associa-lista allarmi"); r.id = "avvisi-allarme";
  r.append(el("h3","Sistema di allarme"), stato, lista);
  fetch("/api/allarmi").then(x=>x.json()).then(j=>{
    stato.textContent = j.telegram ? "Scegli quali messaggi ricevere su Telegram. Nel Registro restano scritti tutti." : "Per riceverli configura prima Telegram qui sopra.";
    lista.append(...j.allarme.map(v=>{
      const riga = el("div","","allarme"), testa = el("label","","scelta-d"), c = el("input"), testo = el("span",v.nome);
      c.type = "checkbox"; c.checked = v.attivo; testo.append(el("small",v.aiuto)); testa.append(c, testo);
      c.onchange = async()=>{const x = await invia("/api/allarmi",{k:v.k, attivo:c.checked}).catch(()=>null);
        if(!x || !x.ok){c.checked = !c.checked; avvisa("Non salvato","Riprova.")}};
      riga.append(testa); return riga;
    }));
  }).catch(()=>{stato.textContent = "Sistema non raggiungibile"});
  return r;
}
function riquadroAllarmi(){
  const r = el("div","","riquadro"), stato = el("div","Controllo...","muto"), lista = el("div","","associa-lista allarmi");
  r.append(el("h3","Avvisi importanti"), stato, lista);
  fetch("/api/allarmi").then(x=>x.json()).then(j=>{
    stato.textContent = j.telegram ? "Arriva un messaggio quando il problema comincia e uno quando si risolve." : "Per riceverli configura prima Telegram qui sopra.";
    const salva = async (corpo, annulla) => {const x = await invia("/api/allarmi",corpo).catch(()=>null); if(!x || !x.ok){annulla(); avvisa("Non salvato","Riprova.")}};
    lista.append(...j.voci.map(v=>{
      const riga = el("div","","allarme"), testa = el("label","","scelta-d"), c = el("input"), testo = el("span",v.nome);
      c.type = "checkbox"; c.checked = v.attivo; testo.append(el("small",v.aiuto)); testa.append(c, testo);
      const s = scelte(v.opzioni); s.value = v.valore; s.disabled = !v.attivo;
      const l = el("label",v.domanda,"soglia"); l.append(s);
      let prima = String(v.valore);
      c.onchange = () => {s.disabled = !c.checked; salva({k:v.k, attivo:c.checked}, ()=>{c.checked = !c.checked; s.disabled = !c.checked})};
      s.onchange = () => {const vecchio = prima; prima = s.value; salva({k:v.k, valore:Number(s.value)}, ()=>{s.value = prima = vecchio})};
      riga.append(testa, l); return riga;
    }));
  }).catch(()=>{stato.textContent = "Sistema non raggiungibile"});
  return r;
}

function riquadroSpegnimento(){
  const r = el("div","","riquadro"), stato = el("div","Controllo...","muto"), t = el("div","","azioni");
  const spegni = bottone("Spegni il sistema","rosso",async()=>{
    if(!await finestrella({titolo:"Spegni il sistema", pericolo:true, ok:"Spegni",
        testo:"Il pannello, le automazioni, il termostato e l'antigelo si fermano. Per riaccenderlo devi staccare e riattaccare l'alimentatore."})) return;
    spegni.disabled = true; stato.textContent = "Spengo il riscaldamento e poi il sistema...";
    let x, j = {};
    try{ x = await invia("/api/sistema/spegni"); j = await x.json().catch(()=>({})) }
    catch(e){stato.textContent = "Sistema non raggiungibile"; spegni.disabled = false; return}
    if(!x.ok){stato.textContent = "Non spento."; spegni.disabled = false; avvisa("Non spento", j.detail || "Errore"); return}
    stato.textContent = "Spegnimento in corso. Aspetta che la lucina verde smetta di lampeggiare prima di togliere l'alimentatore.";
  });
  let accensione = "";
  const riavvia = bottone("↻ Riavvia il sistema","giallo",async()=>{
    if(!await finestrella({titolo:"Riavvia il sistema", ok:"Riavvia", testo:"Il pannello torna disponibile da solo dopo circa un minuto o due."})) return;
    let x, j = {};
    try{ x = await invia("/api/sistema/riavvia"); j = await x.json().catch(()=>({})) }
    catch(e){avvisa("Non riavviato","Sistema non raggiungibile"); return}
    if(!x.ok){avvisa("Non riavviato", j.detail || "Errore"); return}
    aspettaRiavvio(accensione);
  });
  spegni.hidden = riavvia.hidden = true; t.append(riavvia, spegni);
  r.append(el("h3","Riavvio e spegnimento"), stato, t);
  fetch("/api/manutenzione").then(x=>x.json()).then(m=>{
    spegni.hidden = !m.pronto; riavvia.hidden = !m.riavvio; accensione = m.accensione;
    stato.textContent = m.riavvio ? "Spegni da qui prima di togliere la corrente: così la scheda di memoria non si rovina."
      : "Da fare una volta sola: copia il nuovo abilita-sistema.sh in /home/admin e con PuTTY lancia: cd /home/admin && sudo bash abilita-sistema.sh";
  }).catch(()=>{stato.textContent = "Sistema non raggiungibile"});
  return r;
}
// copre tutta la pagina finche il Raspberry non e ripartito e il pannello risponde di nuovo
async function aspettaRiavvio(prima){
  const velo = el("dialog","","riavvio"), testo = el("p","Il sistema si sta riavviando. Non chiudere questa pagina.");
  velo.append(el("i","","rotella"), el("h2","Riavvio in corso"), testo);
  velo.addEventListener("cancel", e=>e.preventDefault());
  document.body.append(velo); velo.showModal();
  const da = Date.now(), pausa = s => new Promise(f=>setTimeout(f,s*1000));
  for(;;){
    await pausa(3);
    if(Date.now()-da > 240000) testo.textContent = "Ci sta mettendo più del previsto. Controlla l'alimentatore e il cavo di rete: la pagina continua a provare.";
    try{
      const x = await fetch("/api/manutenzione",{cache:"no-store", signal:AbortSignal.timeout(4000)});
      if(x.status===401) break;                         // e ripartito e chiede di nuovo la password
      if(x.ok && (await x.json()).accensione!==prima) break;
    }catch(e){}
  }
  velo.querySelector("h2").textContent = "Di nuovo online"; velo.querySelector("i").remove(); testo.textContent = "Ricarico la pagina...";
  await pausa(1.5); location.reload();
}
// ------- Registro degli eventi
const FILTRI = [["","Tutto",""],["allarme","Allarme","🛡️"],["porte","Porte e finestre","🚪"],["movimento","Movimento","🚶"],["tasti","Tasti","🔘"],["rele","Relè e prese","🔌"],["caldaia","Caldaia","🔥"],
  ["termostato","Termostati","🌡️"],["automazioni","Automazioni","⚡"],["impostazioni","Impostazioni","⚙️"],["avvisi","Avvisi","⚠️"]];
let filtroRegistro = "", righeRegistro = [], giornoRegistro = "oggi", giorniRegistro = [], oggiRegistro = "";
function paginaRegistro(){
  if($("#registro")) return;
  const radice = el("div"); radice.id = "registro";
  const filtri = el("div","","filtri"), lista = el("div","","riquadro"), fondo = el("div","","azioni");
  lista.style.marginTop = "0";
  const scrivi = () => {
    for(const b of filtri.children){const si = b.dataset.f===filtroRegistro; b.classList.toggle("giallo",si); b.setAttribute("aria-pressed",si)}
    const righe = righeRegistro.filter(r=>!filtroRegistro || r[1]===filtroRegistro).slice(0,400), pezzi = [];
    let giorno = "";
    for(const [quando,tipo,testo,colore] of righe){
      const q = new Date(quando*1000), g = q.toLocaleDateString("it-IT",{weekday:"long",day:"numeric",month:"long"});
      if(g!==giorno){giorno = g; pezzi.push(el("h3",g,"giorno"))}
      const r = el("div","","voce-reg "+tipo+(colore?" c-"+colore:"")), f = FILTRI.find(f=>f[0]===tipo);
      r.append(el("time",q.toLocaleTimeString("it-IT",ore12({hour:"2-digit",minute:"2-digit",second:"2-digit"}))), el("span",f?f[2]:"•"), el("div",testo));
      pezzi.push(r);
    }
    lista.replaceChildren(...(pezzi.length?pezzi:[el("div","Ancora nessun evento qui.","muto")]));
  };
  for(const [f,nome,icona] of FILTRI){
    const b = bottone((icona?icona+" ":"")+nome,"",()=>{filtroRegistro = f; scrivi()}); b.dataset.f = f; filtri.append(b);
  }
  // il giorno: si sfoglia fra quelli che hanno eventi
  const giorni = el("div","","riquadro reg-giorni"), quale = el("input"); quale.type = "date"; quale.id = "reg-giorno";
  const vai = g => {giornoRegistro = g===oggiRegistro ? "oggi" : g; carica()};
  const scelto = () => giornoRegistro==="oggi" ? oggiRegistro : giornoRegistro;
  const sfoglia = passo => {
    const elenco = [...new Set([...giorniRegistro, oggiRegistro])].sort(), ora = scelto();
    const g = passo<0 ? elenco.filter(x=>x<ora).pop() : elenco.find(x=>x>ora);
    if(g) vai(g);
  };
  const prima = bottone("◀","",()=>sfoglia(-1)), dopo = bottone("▶","",()=>sfoglia(1));
  prima.title = "Giorno precedente"; dopo.title = "Giorno successivo"; prima.id = "reg-prima"; dopo.id = "reg-dopo";
  quale.onchange = () => {if(quale.value) vai(quale.value)};
  const scarica = g => {location.href = "/api/registro/csv?giorno="+g+"&tipo="+filtroRegistro};
  const riga = el("div","","reg-scelta"), tasti = el("div","","azioni");
  riga.append(prima, quale, dopo);
  tasti.append(bottone("⬇ Scarica il giorno","",()=>scarica(scelto())), bottone("⬇ Scarica tutto","",()=>scarica("")),
    bottone("✉ Invia per email","",async()=>{
      try{
        const x = await invia("/api/registro/email",{giorno:scelto(), tipo:filtroRegistro}), j = await x.json().catch(()=>({}));
        avvisa("Email", x.ok ? j.messaggio : (typeof j.detail==="string" ? j.detail : "Invio non riuscito"));
      }catch(e){avvisa("Email","Sistema non raggiungibile")}
    }));
  giorni.append(riga, tasti, el("div","Scarica e invia rispettano il filtro scelto qui sopra.","muto"));
  const carica = async () => {
    const chiesto = giornoRegistro;
    const r = await fetch("/api/registro?giorno="+chiesto,{cache:"no-store"}).then(x=>x.json()).catch(()=>null);
    if(!r || !r.righe || chiesto!==giornoRegistro) return;
    righeRegistro = r.righe; giorniRegistro = r.giorni; oggiRegistro = r.oggi;
    if(document.activeElement!==quale){quale.value = r.giorno; quale.max = r.oggi}
    const elenco = [...new Set([...r.giorni, r.oggi])];
    prima.disabled = !elenco.some(x=>x<r.giorno); dopo.disabled = !elenco.some(x=>x>r.giorno);
    scrivi();
  };
  fondo.append(bottone("Svuota il registro","rosso",async()=>{
    if(await finestrella({titolo:"Svuota il registro", testo:"Gli eventi di tutti i giorni saranno cancellati. Non si può annullare.", ok:"Svuota", pericolo:true})){
      await invia("/api/registro/svuota",{}); await carica();
    }
  }));
  giornoRegistro = "oggi";
  radice.append(filtri, giorni, lista, fondo); $("#vista").append(radice); carica();
  const giro = setInterval(()=>{ if(!radice.isConnected){clearInterval(giro); return} carica() }, 5000);
}

// ------- uscita HDMI: il monitor touch collegato alla Raspberry
function paginaSchermo(){
  if($("#hdmi")) return;
  const radice = el("div"); radice.id = "hdmi"; radice.className = "uv"; $("#vista").append(radice);
  radice.append(el("div","Controllo...","riquadro"));
  seguiSchermo(radice);
}
async function seguiSchermo(radice){     // lo stato si aggiorna da solo; le scelte non vengono toccate mentre le cambi
  let modulo = null;
  while(radice.isConnected){
    try{
      const v = await (await fetch("/api/schermo/impostazioni")).json();
      if(!modulo){modulo = moduloSchermo(v); radice.replaceChildren(...modulo.pezzi)}
      modulo.stato(v);
    }catch(e){}
    await new Promise(f=>setTimeout(f,4000));
  }
}
// un interruttore con la sua scritta
function leva(testo, su, cambia){
  const riga = el("div","","riga-menu uv-leva"+(su?" su":"")), b = el("button","","leva-menu");
  b.type = "button"; b.append(el("span",testo), el("i")); b.setAttribute("role","switch"); b.setAttribute("aria-checked",su);
  riga.metti = x => {riga.classList.toggle("su",x); b.setAttribute("aria-checked",x)};
  b.onclick = () => {riga.metti(!riga.classList.contains("su")); if(cambia) cambia(riga.classList.contains("su"))};
  Object.defineProperty(riga,"su",{get:()=>riga.classList.contains("su")});
  riga.append(b); return riga;
}
// scelta a tasti affiancati: uno solo acceso
function aTasti(opzioni, valore, cambia){
  const g = el("div","","uv-scelta"); g.valore = String(valore);
  for(const [k,nome] of opzioni){
    const b = el("button",nome); b.type = "button"; b.setAttribute("aria-pressed", String(k)===g.valore);
    b.onclick = () => {g.valore = String(k); for(const x of g.children) x.setAttribute("aria-pressed", x===b); if(cambia) cambia(g.valore)};
    g.append(b);
  }
  return g;
}
function moduloSchermo(v){
  let c = v.conf, ultimo = v;
  const riquadro = (titolo, ...cose) => {const r = el("div","","riquadro"); if(titolo) r.append(el("h3",titolo)); r.append(...cose); return r};
  const NOMI_PAGINE = {termostato:"Termostato", allarme:"Allarme", energia:"Energia", luci:"Luci", prese:"Prese"};
  const linguette = el("div","","uv-linguette"), fogli = {}, tasti = {}, stati = {}, usi = {};
  let aperta = c.uscita;
  const apri = q => {aperta = q; for(const k in fogli){fogli[k].hidden = k!==q; tasti[k].setAttribute("aria-selected", k===q)}};
  const inUso = () => {
    for(const k in tasti){
      tasti[k].querySelector("em").hidden = !(c.attivo && c.uscita===k);
      usi[k].metti(c.attivo && c.uscita===k);
    }
  };
  for(const q of ["hdmi","dsi"]){
    const NOME = q.toUpperCase(), u = c.uscite[q], foglio = el("div","","uv-foglio");
    const t = el("button"); t.type = "button"; t.setAttribute("role","tab"); t.append(el("span","Uscita "+NOME), el("em","in uso"));
    t.onclick = () => apri(q); tasti[q] = t; linguette.append(t);
    const esito = el("div","","muto uv-esito"); esito.setAttribute("aria-live","polite");
    const pulisci = () => {esito.textContent = ""};
    const sinistra = el("div"), destra = el("div"), griglia = el("div","","uv-griglia"); griglia.append(sinistra, destra);

    // ---- il monitor
    const usa = leva("Usa questa uscita", c.attivo && c.uscita===q, pulisci); usi[q] = usa;
    const stato = el("div"); stati[q] = stato;
    sinistra.append(riquadro("Monitor "+NOME, usa, stato,
      el("div","Si usa un monitor alla volta: accendendo questa uscita l'altra si spegne.","muto uv-nota")));

    // ---- come e montato (il DSI nasce in verticale)
    let verso = null, capovolto = null;
    if(q==="dsi"){
      verso = aTasti([["verticale","Verticale"],["orizzontale","Orizzontale"]], u.verso, pulisci); verso.classList.add("uv-verso");
      for(const [i,b] of [...verso.children].entries()) b.prepend(el("i","",i?"uv-largo":"uv-alto"));
      capovolto = leva("Capovolto (gira di 180°)", u.capovolto, pulisci);
      sinistra.append(riquadro("Come è montato", verso, capovolto));
    }

    // ---- scritte, comandi, scorrimento, luminosita
    const grandezza = aTasti([["auto","Automatica"],["1","Normale"],["1.25","Grande"],["1.5","Molto grande"],["1.75","Enorme"],["2","Doppia"]], u.grandezza, pulisci);
    const mouse = q==="hdmi" ? aTasti([["1","Insieme al touch"],["0","Solo touch"]], u.mouse===false?"0":"1", pulisci) : null;
    const scorri = aTasti([["animato","Animato"],["subito","Senza animazione"],["spento","Spento"]], u.scorri, pulisci);
    const cose_ = [el("div","Grandezza di scritte e tasti","muto uv-titolino"), grandezza];
    if(mouse) cose_.push(el("div","Mouse","muto uv-titolino"), mouse);
    cose_.push(el("div","Scorrimento col dito fra le schede","muto uv-titolino"), scorri,
      el("div","Se sulla Raspberry 3 va a scatti, usa Senza animazione: la pagina cambia di colpo.","muto uv-nota"));
    let luce = null;
    if(q==="dsi"){
      luce = el("input"); luce.type = "range"; luce.className = "cursore"; luce.min = 10; luce.max = 100; luce.step = 5; luce.value = u.luce;
      luce.setAttribute("aria-label","Luminosità"); luce.oninput = pulisci;
      cose_.push(el("div","Luminosità","muto uv-titolino"), luce);
    }
    const scritte = riquadro(q==="dsi" ? "Scritte, comandi e luminosità" : "Scritte e comandi", ...cose_);

    // ---- le schede sul monitor
    const cose = el("div","","ordine-schermo");
    for(const k of u.ordine){
      const su = u.sezioni.includes(k), riga = el("div","","riga-menu"+(su?" su":"")); riga.dataset.voce_ = k;
      const presa = el("button","","presa-menu"); presa.type = "button"; presa.title = "Sposta";
      presa.setAttribute("aria-label","Sposta "+NOMI_PAGINE[k]); presa.append(el("b"));
      const b = el("button","","leva-menu"); b.type = "button"; b.append(el("span",NOMI_PAGINE[k]), el("i"));
      b.setAttribute("role","switch"); b.setAttribute("aria-checked",su);
      b.onclick = () => {b.setAttribute("aria-checked",riga.classList.toggle("su")); pulisci()};
      riga.append(presa,b); cose.append(riga);
      trascinaVoce(riga, presa, ()=>[...cose.children].map(x=>x.dataset.voce_), ()=>{esito.textContent = "Ordine cambiato: premi Salva."});
    }
    const pagine = riquadro("Schede sul monitor",
      el("div","Trascina le tre lineette per cambiare l'ordine: la prima è quella che si apre. L'interruttore la mostra o la nasconde.","muto"), cose);
    const fermo = riquadro("Quando nessuno lo tocca", el("div","Screensaver, foto e schermo nero di notte.","muto"),
      bottone("Apri Aspetto e screensaver","",()=>vaiA("aspetto")));
    if(q==="dsi") destra.append(pagine, scritte, fermo);
    else{sinistra.append(scritte); destra.append(pagine, fermo)}

    const salva = bottone("Salva","giallo grande-tasto",async()=>{
      if(mouse && mouse.valore==="0" && c.uscite.hdmi.mouse!==false){     // se il monitor si presentasse come un mouse, non risponderebbe piu
        let ora = ultimo; try{ ora = await (await fetch("/api/schermo/impostazioni")).json() }catch(e){}
        if(!ora.toccato && !await finestrella({titolo:"Disabilitare il mouse?", ok:"Disabilita",
            testo:"Dall'ultimo riavvio non ho ancora ricevuto un tocco dal monitor: per sicurezza toccalo una volta e riprova. Se continui e il monitor non risponde più, riabilita il mouse da qui."})) return;
      }
      const scelta = {uscita:q, attivo:usa.su, ordine:[...cose.children].map(x=>x.dataset.voce_),
        sezioni:[...cose.children].filter(x=>x.classList.contains("su")).map(x=>x.dataset.voce_),
        grandezza:grandezza.valore, mouse:mouse ? mouse.valore==="1" : u.mouse, scorri:scorri.valore};
      if(q==="dsi") Object.assign(scelta, {verso:verso.valore, capovolto:capovolto.su, luce:Number(luce.value)});
      const r = await invia("/api/schermo/impostazioni", scelta), j = await r.json().catch(()=>({}));
      if(!r.ok){avvisa("Uscita video", typeof j.detail==="string"?j.detail:"Dati non validi"); return}
      try{c = (await (await fetch("/api/schermo/impostazioni")).json()).conf; inUso(); disegna_(ultimo)}catch(e){}
      esito.textContent = j.riavvio ? "Salvato. Lo schermo si riavvia: ci mette fino a un minuto." : "Salvato. Lo schermo si aggiorna in pochi secondi.";
    });
    foglio.append(griglia, salva, esito); fogli[q] = foglio;
  }
  const disegna_ = v => {
    ultimo = v;
    const riga = (nome, valore, classe) => {const r = el("div","","rigavpn"); r.append(el("span",nome,"muto"), el("span",valore,"stato-d "+classe)); return r};
    for(const q in stati){
      const box = stati[q], uso = c.uscita===q;
      const chiave = JSON.stringify([uso,c.attivo,v.toccato,v.monitor,v.touch,v.dsi,v.installato,v.aggiornato,v.vivo,v.risoluzione]);
      if(box.dataset.chiave===chiave) continue;
      box.dataset.chiave = chiave; box.replaceChildren();
      if(q==="hdmi") box.append(
        v.monitor===null ? riga("Presa HDMI","Non rilevata","allerta") : riga("Presa HDMI", v.monitor?"Monitor collegato":"Nessun monitor", v.monitor?"si":"no"),
        riga("Tocco (cavo USB)", v.touch?"Riconosciuto":"Non visto", v.touch?"si":"no"));
      else box.append(
        riga("Monitor", v.dsi.monitor?"Collegato":"Non visto", v.dsi.monitor?"si":"no"),
        riga("Tocco", v.dsi.touch?"Riconosciuto":"Non visto", v.dsi.touch?"si":"no"));
      if(uso && c.attivo) box.append(riga("Prova del dito", v.toccato?"Il tocco arriva":"Tocca il monitor", v.toccato?"si":"allerta"),
        riga("Schermo", v.vivo ? "In funzione"+(v.risoluzione?" · "+v.risoluzione:"") : !v.installato ? "Da installare" : !v.aggiornato ? "Da aggiornare" : "Fermo",
          v.vivo?"si":v.installato&&v.aggiornato?"ko":"allerta"));
      const comando = (testo, quale) => {const code = el("code",quale); box.append(el("p",testo), code, bottone("Copia il comando","",()=>copiaTesto(quale,code)))};
      if(q==="dsi" && !v.dsi.preparato){
        comando("Prima va preparata la Raspberry. Collega il monitor DSI a Raspberry spenta, accendi, apri PuTTY e scrivi questo comando (serve internet, qualche minuto). Poi riavvia con sudo reboot.", v.dsi.comando);
        box.append(el("p","Fallo solo con il monitor collegato: senza, potresti non vedere immagini nemmeno sull'HDMI. Si annulla con lo stesso comando, scrivendo --senza-dsi al posto di --dsi.","muto uv-nota"));
      }else if(q==="hdmi" && (!v.installato || !v.aggiornato))
        comando((v.installato?"La nuova grafica ha bisogno di un altro passaggio":"La prima volta va preparata la Raspberry")
          +": serve internet e ci vogliono diversi minuti. Apri PuTTY e scrivi questo comando.", v.comando);
      else if(uso && c.attivo && !v.vivo) box.append(el("p","Dopo un riavvio il monitor impiega circa un minuto. Se resta fermo, da PuTTY: sudo systemctl restart casahub-schermo"));
    }
  };
  inUso(); apri(aperta);
  const nota = el("p","I colori sono quelli scelti in Aspetto. Stanze, orari e impostazioni si cambiano da telefono o computer; il PIN in Allarme, Impostazioni allarme.","muto");
  return {pezzi:[linguette, fogli.hdmi, fogli.dsi, nota], stato:disegna_};
}
// ------- Impostazioni, Audio: i suoni dei tasti del monitor
function paginaAudio(){
  if($("#suoni-tasti")) return;
  const radice = el("div"); radice.id = "suoni-tasti"; radice.className = "uv"; $("#vista").append(radice);
  radice.append(el("div","Controllo...","riquadro"));
  fetch("/api/audio").then(r=>r.json()).then(v=>{
    const esito = el("div","","muto uv-esito"); esito.setAttribute("aria-live","polite");
    const pulisci = () => {esito.textContent = ""};
    const suono = leva("Suono dei tasti sul monitor", v.suono, pulisci);
    const primo = el("div","","riquadro"); primo.style.marginTop = "0";
    primo.append(suono, el("div","Suona a ogni tocco: termostato, allarme, luci, prese, stanze dello screensaver e PIN.","muto uv-nota"));
    let click = v.click;
    const volume = el("input"); volume.type = "range"; volume.className = "cursore"; volume.min = 0; volume.max = 100; volume.step = 5; volume.value = v.volume;
    volume.setAttribute("aria-label","Volume"); volume.oninput = pulisci; volume.onchange = () => raptorClick.suona(click, Number(volume.value));
    const lista = el("div","","uv-click");
    raptorClick.nomi.forEach((nome,n)=>{
      const b = el("button"); b.type = "button"; b.append(el("small",String(n+1)), el("span","▶ "+nome)); b.setAttribute("aria-pressed", click===n+1);
      b.onclick = () => {click = n+1; for(const x of lista.children) x.setAttribute("aria-pressed", x===b); pulisci(); raptorClick.suona(click, Number(volume.value))};
      lista.append(b);
    });
    const scegli = el("div","","riquadro");
    scegli.append(el("h3","Scegli il click"), el("div","Toccane uno per sentirlo su questo apparecchio.","muto"), lista);
    const presa = aTasti([["jack","Presa cuffie"],["hdmi","Monitor HDMI"]], v.audio, pulisci);
    const forte = el("div","","riquadro"); forte.append(el("h3","Volume"), volume);
    const esce = el("div","","riquadro");
    esce.append(el("h3","Esce da"), presa, el("div","Il monitor DSI non ha altoparlanti: serve una cassa amplificata nella presa cuffie della Raspberry.","muto uv-nota"));
    const griglia = el("div","","uv-griglia"); griglia.append(forte, esce);
    const salva = bottone("Salva","giallo grande-tasto",async()=>{
      const r = await invia("/api/audio",{suono:suono.su, click:click, volume:Number(volume.value), audio:presa.valore}), j = await r.json().catch(()=>({}));
      if(!r.ok){avvisa("Audio", typeof j.detail==="string"?j.detail:"Dati non validi"); return}
      esito.textContent = j.riavvio ? "Salvato. Lo schermo si riavvia: ci mette fino a un minuto." : "Salvato. Il monitor si aggiorna in pochi secondi.";
    });
    radice.replaceChildren(primo, scegli, griglia, salva, esito);
  }).catch(()=>{radice.textContent = "Sistema non raggiungibile"});
}
// ------- VPN Tailscale
function paginaVpn(){
  if($("#vpn")) return;
  const radice = el("div"); radice.id = "vpn"; $("#vista").append(radice);
  radice.append(el("div","Controllo...","riquadro"));
  seguiVpn(radice);
}
async function seguiVpn(radice){        // si aggiorna da sola finche la pagina e aperta
  let prima = "";
  while(radice.isConnected){
    try{
      const v = await (await fetch("/api/vpn")).json(), ora = JSON.stringify(v);
      if(ora!==prima && radice.isConnected && !radice.querySelector(".gira")){ prima = ora; disegnaVpn(radice, v) }
    }catch(e){}
    await new Promise(f=>setTimeout(f,3000));
  }
}
// gli appunti "veri" funzionano solo in https: qui si seleziona il testo e si copia alla vecchia maniera
function copiaTesto(testo, dove){
  const scelta = window.getSelection(), tratto = document.createRange();
  tratto.selectNodeContents(dove); scelta.removeAllRanges(); scelta.addRange(tratto);
  try{ document.execCommand("copy") }catch(e){}
}
function disegnaVpn(radice, v){
  const riga = (nome, valore) => {const r = el("div","","rigavpn"); r.append(el("span",nome,"muto"), el("b",valore)); return r};
  const comanda = (testo, classe, c, domanda) => bottone(testo, classe, async()=>{
    if(domanda && !await finestrella({titolo:testo, testo:domanda, ok:"Conferma", pericolo:true})) return;
    const r = await invia("/api/vpn/"+c);
    if(!r.ok){const j = await r.json().catch(()=>({})); avvisa("Non riuscito", typeof j.detail==="string"?j.detail:"Errore")}
  });
  const a = el("div","","riquadro"); a.style.marginTop = "0";
  a.append(el("h3","Tailscale"), el("div","Una rete privata fra il sistema e i tuoi telefoni e computer: usi Raptor Hub anche fuori casa, senza aprire porte sul router.","muto"));
  const tasti = el("div","","azioni"), attiva = v.stato==="Running";
  if(!v.pronto){
    a.append(el("p",(v.abilitato?"Aggiorna":"Abilita")+" una volta le funzioni di sistema: copia il nuovo abilita-sistema.sh in /home/admin e da PuTTY scrivi:"),
      el("code","cd /home/admin && sudo bash abilita-sistema.sh"));
  }else if(v.installando){
    const s = el("p"); s.append(el("i","","rotella"), el("span"," "+(v.nota.messaggio||"Installo Tailscale..."))); s.className = "attesa-vpn"; a.append(s);
  }else if(!v.installato){
    if(v.nota.errore) a.append(el("p",v.nota.messaggio));
    a.append(el("p","Tailscale non è ancora installato. Serve internet e bastano pochi minuti."));
    tasti.append(comanda("Installa Tailscale","giallo","installa"));
  }else{
    const scritta = {Running:["Attiva","si"], Stopped:["Spenta","no"], NeedsLogin:["Da collegare","allerta"], Starting:["Si sta avviando","allerta"], NeedsMachineAuth:["Da approvare sul sito Tailscale","allerta"]}[v.stato] || ["Servizio non pronto","ko"];
    const s = el("p"); s.append(el("span",scritta[0],"stato-d "+scritta[1])); a.append(s);
    if(attiva){
      a.append(riga("Indirizzo IP Tailscale", v.ip||"--"), riga("Nome", v.nome||"--"));
      if(v.ip) a.append(riga("Da fuori casa apri", "http://"+v.ip+":"+(location.port||"60000")));
      tasti.append(comanda("Spegni la VPN","rosso","giu","Se ora sei collegato da fuori casa perderai subito l'accesso, e potrai riattivarla solo da casa."),
        comanda("Scollega l'account","rosso","esci","Il sistema esce dalla tua rete Tailscale: per riaverlo dovrai accedere di nuovo. Se sei fuori casa perderai l'accesso."));
    }else{
      if(v.accesso){
        const l = el("a","Accedi a Tailscale","btn giallo"); l.href = v.accesso; l.target = "_blank"; l.rel = "noopener";
        const indirizzo = el("div", v.accesso, "link-vpn"), azioni = el("div","","azioni");
        const copia = bottone("Copia il link","",()=>{copiaTesto(v.accesso, indirizzo); copia.textContent = "✓ Copiato"});
        azioni.append(l, copia);
        a.append(el("p","Apri questo indirizzo nel browser del telefono o del PC, accedi con il tuo account Tailscale (se non lo hai, lo crei lì) e conferma il sistema. Questa pagina si aggiorna da sola."),
          indirizzo, azioni, el("div","Il link serve a collegare questo sistema: non mandarlo ad altri.","muto"));
      }else tasti.append(comanda("Attiva la VPN","giallo","su"));
    }
  }
  a.append(tasti);
  const b = el("div","","riquadro"), passi = el("ol");
  for(const t of ["Premi Installa Tailscale, poi Attiva la VPN, e accedi con il tuo account.",
    "Sul telefono installa l'app Tailscale e accedi con lo stesso account.",
    "Con l'app attiva apri l'indirizzo scritto qui sopra: entri in Raptor Hub con la solita password.",
    "Nel sito di Tailscale, alla voce Machines, puoi scegliere Disable key expiry per il sistema: altrimenti dopo qualche mese chiede di accedere di nuovo."]) passi.append(el("li",t));
  b.append(el("h3","Come si usa"), passi);
  radice.replaceChildren(a,b);
}

function paginaManutenzione(){
  if($("#manutenzione")) return;
  const radice = el("div"); radice.id = "manutenzione";
  const a = riquadroAggiornamento(); a.style.marginTop = "0";
  radice.append(a, riquadroStorico(), riquadroBackup(), riquadroSpegnimento()); $("#vista").append(radice);
}
// backup: tutto in un file protetto da password
function riquadroBackup(){
  const r = el("div","","riquadro"); r.id = "backup";
  const segreto = () => {      // non e un campo "password", se no il browser chiede di salvarlo
    const i = el("input"), nascondi = CSS.supports("-webkit-text-security","disc");
    i.type = nascondi ? "text" : "password"; if(nascondi) i.style.webkitTextSecurity = "disc";
    i.autocomplete = "off"; i.autocapitalize = "none"; i.spellcheck = false; return i;
  };
  const errore = (titolo,j) => avvisa(titolo, typeof j.detail==="string" ? j.detail : "Errore");
  const p1 = segreto(), p2 = segreto(), campi = el("div","","modulo");
  campi.append(campo("Password del backup (almeno 6 caratteri)",p1), campo("Ripeti la password",p2));
  const esito = el("div","","muto"), tasti = el("div","","azioni"), locali = el("div"), chiavetta = el("div"), nota = el("div");
  esito.setAttribute("aria-live","polite");
  const scarica = nome => {const a = el("a"); a.href = "/api/backup/file/"+encodeURIComponent(nome); a.download = nome; document.body.append(a); a.click(); a.remove()};
  const crea = dove => async () => {
    if(p1.value.length<6){avvisa("Backup","La password deve avere almeno 6 caratteri."); return}
    if(p1.value!==p2.value){avvisa("Backup","Le due password non sono uguali."); return}
    esito.textContent = "Preparo il backup...";
    let j = {};
    try{
      const x = await invia("/api/backup",{password:p1.value, dove:dove}); j = await x.json().catch(()=>({}));
      if(!x.ok){esito.textContent = ""; await errore("Backup non riuscito",j); leggi(); return}
    }catch(e){esito.textContent = "Sistema non raggiungibile"; return}
    esito.textContent = j.messaggio; if(dove==="scarica") scarica(j.nome);
    p1.value = p2.value = ""; leggi();
  };
  tasti.append(bottone("Salva sulla Raspberry","giallo",crea("locale")), bottone("Salva su chiavetta USB","",crea("usb")),
    bottone("Scarica su questo dispositivo","",crea("scarica")), bottone("Invia per email","",crea("email")));
  const ripristina = async (nome, da) => {
    const pw = segreto(), spunta = el("input"), riga = el("label","","scelta-d"), extra = el("div");
    spunta.type = "checkbox"; spunta.checked = true; riga.append(spunta, el("span","Ripristina anche la rete Zigbee"));
    extra.append(campo("Password del backup",pw), riga);
    if(!await finestrella({titolo:"Ripristinare il backup?", ok:"Ripristina", pericolo:true, extra:extra,
        testo:"Stanze, automazioni, allarme, orari, consumi e password di accesso tornano come nel file "+nome+". Prima salvo una copia di come è adesso, poi Raptor Hub si riavvia."})) return;
    esito.textContent = "Ripristino in corso, non chiudere...";
    let j = {};
    try{
      const x = await invia("/api/backup/ripristina",{nome:nome, da:da, password:pw.value, zigbee:spunta.checked}); j = await x.json().catch(()=>({}));
      if(!x.ok){esito.textContent = ""; errore("Non ripristinato",j); return}
    }catch(e){esito.textContent = "Sistema non raggiungibile"; return}
    esito.textContent = j.messaggio+" La pagina si ricarica da sola.";
    await attendi(5000);
    for(let n=0;n<60;n++){
      try{await fetch("/api/novita",{cache:"no-store"}); location.reload(); return}catch(e){}
      await attendi(2000);
    }
    esito.textContent = "Il pannello non risponde: controlla il sistema con PuTTY.";
  };
  const riga = (titolo, sotto, ...azioni) => {
    const x = el("div","","riga-backup"), testo = el("div"), t = el("div","","azioni");
    testo.append(el("b",titolo), el("div",sotto,"muto")); t.append(...azioni); x.append(testo,t); return x;
  };
  const leggi = async () => {
    let j; try{ j = await (await fetch("/api/backup",{cache:"no-store"})).json() }catch(e){return}
    locali.replaceChildren(...j.locali.map(b=>riga(b.data+(b.nome.includes("prima-del-ripristino")?" · copia prima di un ripristino":b.nome.includes("caricato")?" · file caricato":""),
      "Versione "+b.versione+" · "+b.kb+" KB", bottone("Ripristina","",()=>ripristina(b.nome,"locale")), bottone("Scarica","",()=>scarica(b.nome)),
      bottone("Elimina","rosso",async()=>{
        if(await finestrella({titolo:"Eliminare il backup?", testo:"Il backup del "+b.data+" viene cancellato dalla Raspberry.", ok:"Elimina", pericolo:true})){await invia("/api/backup/elimina",{nome:b.nome}); leggi()}
      }))));
    if(!j.locali.length) locali.append(el("div","Ancora nessun backup sulla Raspberry.","muto"));
    nota.replaceChildren();
    if(!j.usb){
      const c = el("code",j.comando);
      nota.append(el("p","Per la chiavetta USB (e per ripristinare la rete Zigbee) serve un passaggio, una volta sola: copia il nuovo abilita-sistema.sh in /home/admin e in PuTTY scrivi:"),
        c, bottone("Copia il comando","",()=>copiaTesto(j.comando,c)));
    }
  };
  const cercaUsb = bottone("Cerca sulla chiavetta USB","",async()=>{
    chiavetta.replaceChildren(el("div","Leggo la chiavetta...","muto"));
    try{
      const x = await fetch("/api/backup/usb",{cache:"no-store"}), j = await x.json().catch(()=>({}));
      if(!x.ok){chiavetta.replaceChildren(); errore("Chiavetta USB",j); return}
      chiavetta.replaceChildren(...j.file.map(b=>riga(b.nome, "Sulla chiavetta · "+b.kb+" KB", bottone("Ripristina","",()=>ripristina(b.nome,"usb")))));
      if(!j.file.length) chiavetta.append(el("div","Sulla chiavetta non ci sono backup di Raptor Hub.","muto"));
    }catch(e){chiavetta.replaceChildren(el("div","Sistema non raggiungibile","muto"))}
  });
  const file = el("input"); file.type = "file"; file.accept = ".chb"; file.hidden = true;
  file.onchange = async () => {
    const f = file.files[0]; file.value = ""; if(!f) return;
    try{
      const x = await fetch("/api/backup/carica",{method:"POST", headers:{"X-Casa":"1","Content-Type":"application/octet-stream"}, body:f}), j = await x.json().catch(()=>({}));
      if(!x.ok){errore("File non accettato",j); return}
      leggi(); ripristina(j.nome,"locale");
    }catch(e){avvisa("File non accettato","Sistema non raggiungibile")}
  };
  const altri = el("div","","azioni"); altri.append(cercaUsb, bottone("Carica un file da questo dispositivo","",()=>file.click()));
  r.append(el("h3","Backup e ripristino"), el("div","Salva nomi, stanze, automazioni, allarme, orari, consumi, chiavi e la rete Zigbee. Il file è protetto dalla password che scrivi qui: senza quella non si può ripristinare, quindi conservala.","muto"),
    campi, tasti, esito, Object.assign(el("h3","Ripristina"),{className:"ripristina-t"}), locali, chiavetta, altri, file, nota);
  leggi();
  return r;
}
// cosa ha portato la versione che si sta usando
function riquadroStorico(){
  const box = el("div","","riquadro"), titolo = el("h3","Novità della versione installata"), elenco = el("div","Carico...","muto"), TIPI = {nuovo:"Nuovo", migliorato:"Migliorato", corretto:"Corretto"};
  box.id = "installata"; box.append(titolo, elenco);
  (async()=>{
    try{
      const j = await (await fetch("/api/novita")).json();
      const v = j.versioni.find(v=>v.versione===j.attuale) || {versione:j.attuale, voci:[]};
      titolo.textContent = "Novità della versione installata ("+v.versione+")";
      elenco.className = ""; elenco.replaceChildren(...v.voci.map(x=>{const r = el("div","","nov-riga"); r.append(el("span",TIPI[x.tipo],"nov-tipo nov-"+x.tipo), el("span",x.testo)); return r}));
    }catch(e){ elenco.textContent = "Non riesco a leggere le novità: ricarica la pagina." }
  })();
  return box;
}
function paginaImpostazioni(){
  if($("#impostazioni")) return;
  const radice = el("div"); radice.id = "impostazioni";
  const a = el("div","","riquadro");
  a.append(el("h3","Collegamento a Tuya"), el("div", !cloudInfo ? "Controllo..." : cloudInfo.configurato ?
    "Configurato (Access ID che finisce con "+cloudInfo.access_id+")." : "Non ancora configurato: segui la procedura guidata."));
  const t1 = el("div","","azioni"); t1.append(bottone("Configurazione guidata","giallo",()=>{passo=0; vaiA("wizard")})); a.append(t1);
  const b = el("div","","riquadro");
  b.append(el("h3","Accesso al pannello"));
  const campi = el("div","","modulo");
  const vecchia = el("input"), nuova = el("input"), ripeti = el("input");
  for(const i of [vecchia,nuova,ripeti]) i.type = "password";
  campi.append(campo("Password attuale",vecchia), campo("Nuova password",nuova), campo("Ripeti la nuova",ripeti));
  const t2 = el("div","","azioni");
  t2.append(bottone("Cambia password","",async()=>{
    if(nuova.value!==ripeti.value) return avvisa("Non cambiata","Le due password nuove sono diverse.");
    const r = await invia("/api/password",{vecchia:vecchia.value,nuova:nuova.value});
    const j = await r.json().catch(()=>({}));
    if(r.ok) for(const i of [vecchia,nuova,ripeti]) i.value = "";
    avvisa(r.ok?"Fatto":"Non cambiata", j.messaggio || j.detail || "Errore");
  }), bottone("Esci","",async()=>{await invia("/api/esci"); location.href="/accesso"}));
  b.append(campi,t2);
  const c = el("div","","riquadro");
  c.append(el("h3","Nome del pannello"));
  const scritta = el("input"); scritta.maxLength = 20; scritta.value = $(".logo").dataset.nome;
  const riga = el("div","","modulo"); riga.append(campo("Nome in alto (l'ultima parola è gialla)",scritta));
  const t3 = el("div","","azioni");
  t3.append(bottone("Salva nome","",async()=>{
    const r = await invia("/api/nome",{nome:scritta.value});
    const j = await r.json().catch(()=>({}));
    if(!r.ok) return avvisa("Non salvato", j.detail || "Errore");
    mostraNome(j.nome); scritta.value = j.nome;
  }));
  c.append(riga,t3);
  radice.append(riquadroTesto(), c, a, b, el("div","Versione __VERSIONE__. Sincronizza scarica l'elenco dei dispositivi da Tuya; Scansiona cerca di nuovo gli indirizzi nella rete locale.","riquadro"));
  $("#vista").append(radice);
}

function paginaWizard(){
  if($("#wizard")) return;
  const radice = el("div"); radice.id = "wizard";
  const barra = el("div","","passi");
  PASSI.forEach((x,n)=>barra.append(el("i","",n<=passo?"fatto":"")));
  const [titolo, voci] = PASSI[passo];
  const r = el("div","","riquadro");
  r.append(el("h3","Passo "+(passo+1)+" di "+PASSI.length+" · "+titolo));
  if(passo===0){
    const a = el("a","Apri iot.tuya.com"); a.href="https://iot.tuya.com"; a.target="_blank"; a.rel="noopener noreferrer"; r.append(a);
  }
  const lista = el("ol"); for(const v of voci) lista.append(el("li",v)); r.append(lista);
  const tasti = el("div","","azioni");
  tasti.append(bottone(passo?"Indietro":"Annulla","",()=>{ if(passo){passo--; vaiA("wizard")} else vaiA("impostazioni") }));
  if(passo < PASSI.length-1){
    tasti.append(bottone("Avanti","giallo",()=>{passo++; vaiA("wizard")}));
    r.append(tasti);
  }else{
    const chiave = el("input"), segreto = el("input"); segreto.type="password";
    for(const i of [chiave,segreto]){i.autocomplete="off"; i.spellcheck=false}
    const regione = scelte([["eu","Europa centrale"],["eu-w","Europa occidentale"],["us","America occidentale"],["us-e","America orientale"],["in","India"],["cn","Cina"]]);
    const campi = el("div","","modulo");
    campi.append(campo("Access ID / Client ID",chiave), campo("Access Secret / Client Secret",segreto), campo("Data center del progetto",regione));
    const esito = el("div"); esito.id = "esito";
    const collega = bottone("Collega","giallo",async()=>{
      collega.disabled = true; esito.className = ""; esito.textContent = "Mi collego a Tuya e scarico i dispositivi...";
      try{
        const risposta = await invia("/api/configura",{access_id:chiave.value,secret:segreto.value,regione:regione.value});
        const j = await risposta.json().catch(()=>({}));
        if(risposta.ok){
          segreto.value = ""; cloudInfo = null; scenari = null;
          await avvisa("Configurazione completata", j.messaggio);
          vaiA("casa"); caricaCloud(); return;
        }
        esito.textContent = typeof j.detail==="string" ? j.detail : "Dati non validi";
      }catch(e){esito.textContent = "Sistema non raggiungibile"}
      esito.className = "errore"; collega.disabled = false;
    });
    tasti.append(collega); r.append(campi, tasti, esito);
  }
  radice.append(barra, r); $("#vista").append(radice);
}

function disegna(){
  menuAttivo();
  if(PAGINE[pagina]) $("#titolo").textContent = PAGINE[pagina][1];
  if(pagina==="wizard"){ $("#titolo").textContent = "Configurazione guidata"; paginaWizard(); return }
  if(pagina==="impostazioni"){ paginaImpostazioni(); return }
  if(pagina==="rete"){ paginaRete(); return }
  if(pagina==="vpn"){ paginaVpn(); return }
  if(pagina==="schermo"){ paginaSchermo(); return }
  if(pagina==="audio"){ paginaAudio(); return }
  if(pagina==="sistema"){ paginaSistema(); if(dati) mostraSalute(dati.salute); return }
  if(pagina==="registro"){ paginaRegistro(); return }
  if(pagina==="dataora"){ paginaDataOra(); return }
  if(pagina==="notifiche"){ paginaNotifiche(); return }
  if(pagina==="energia"){ paginaEnergia(); return }
  if(pagina==="allarme"){ if(dati) paginaAllarme(); return }
  if(pagina==="manutenzione"){ paginaManutenzione(); return }
  if(!dati || trascinato || Date.now()<fermaFino) return;   // non ridisegnare mentre si trascina
  const tutti = dati.dispositivi;
  const online = tutti.filter(d=>d.ok), comandabili = online.filter(d=>d.interruttori.length);
  const accesi = comandabili.filter(d=>d.interruttori.some(i=>i.acceso)).length;
  $("#conta").textContent = online.length+" dispositivi online su "+tutti.length+" · "+accesi+(accesi===1?" acceso":" accesi")
    +" · "+(comandabili.length-accesi)+(comandabili.length-accesi===1?" spento":" spenti")+" · "+(tutti.length-online.length)+" offline";
  // il modulo non va ridisegnato mentre lo si compila: si aggiorna solo l'elenco
  if(pagina==="automazioni" && $("#regole")){ elencoRegole(); return }
  if(pagina==="scenari" && opzioni && $("#nuovo-scenario")) return;
  if(pagina==="termostato" && $("#zone")){ elencoZone(); return }
  // non ridisegnare mentre si sta salvando o si sceglie da un elenco
  if(pagina==="sensori" && (riordinando || $("#vista .gira, #vista select:focus"))) return;
  if(pagina==="aspetto"){
    const comera = JSON.stringify(Object.assign({}, document.documentElement.dataset));
    if(menuTrascino || $("#vista select:focus") || ($("#voci-scelta") && $("#vista").dataset.aspetto===comera)) return;
    $("#vista").dataset.aspetto = comera;
  }
  $("#vista").replaceChildren();
  const gateway = tutti.filter(d=>d.tipo==="Gateway").sort((a,b)=>b.ok-a.ok);
  if(pagina==="casa"){
    const visibili = filtroStanze(tutti);
    for(const g of gateway) sezione("Zigbee", g.nome.replace(/zigbee /i,""), visibili.filter(d=>d.gateway===g.id));
    sezione("Zigbee","senza gateway", visibili.filter(d=>d.tipo==="Zigbee" && !gateway.some(g=>g.id===d.gateway)));
    sezione("Dispositivi","Wi-Fi", visibili.filter(d=>d.tipo==="Wi-Fi"));
    if(visibili!==tutti) sezione("I tuoi","gateway", visibili.filter(d=>d.tipo==="Gateway"));
    if(!tutti.length) $("#vista").append(el("div",dati.scansione.in_corso?"Carico i dispositivi...":"Nessun dispositivo: apri Impostazioni, Configurazione guidata.","riquadro"));
  }else if(pagina==="sensori"){
    paginaSensori();
  }else if(pagina==="luci" || pagina==="prese" || pagina==="fancoil" || pagina==="valvole"){
    paginaGenere({luci:"luce", prese:"presa", fancoil:"fancoil", valvole:"valvola"}[pagina]);
  }else if(pagina==="gateway"){
    sezione("I tuoi","gateway", gateway);
  }else if(pagina==="automazioni"){
    paginaAutomazioni();
  }else if(pagina==="termostato"){
    paginaTermostato();
  }else if(pagina==="scenari"){
    paginaScenari();
  }else if(pagina==="aspetto"){
    paginaAspetto();
  }else{
    $("#vista").append(el("div", PAGINE[pagina][1]+": in arrivo in una prossima versione.","riquadro"));
  }
}

// 24 ore o 12 ore (AM/PM), come scelto in Data e ora
function ore12(opzioni){return Object.assign({hour12: document.documentElement.dataset.ore==="12"}, opzioni)}
let prossimoGiro = null;
let scartoOra = null;
function mostraOra(){
  if(scartoOra===null) return;
  const d = new Date(Date.now()+scartoOra), q = $("#adesso");      // gia spostata nel fuso della Raspberry
  q.hidden = false;
  q.firstChild.textContent = d.toLocaleTimeString("it-IT",ore12({timeZone:"UTC", hour:"2-digit", minute:"2-digit"}));
  q.lastChild.textContent = d.toLocaleDateString("it-IT",{timeZone:"UTC", weekday:"long", day:"numeric", month:"long"});
}
setInterval(mostraOra,1000);
// ------- Impostazioni, Sistema: e tutto collegato?
function mostraSalute(s){
  const r = $("#salute"); if(!r) return;
  const riga = (icona, nome, dettaglio, ok, parola) => {
    const x = el("div","","voce-salute"), t = el("div");
    t.append(el("b",nome)); if(dettaglio) t.append(el("small",dettaglio));
    x.append(el("span",icona,"simbolo"), t, el("span",parola,"stato-d "+(ok===null?"no":ok?"si":"ko"))); return x;
  };
  if(!s){r.replaceChildren(riga("🏠","Raptor Hub","Controlla che sia acceso e che il telefono sia sulla rete di casa.",false,"Non raggiungibile")); return}
  const fuori = dati.dispositivi.filter(d=>!d.ok);
  const righe = [riga("🏠","Raptor Hub","Il pannello che stai usando",true,"Attivo"),
    riga("📶","Rete "+s.tipo, s.ip?"Indirizzo "+s.ip:"Controlla il cavo o il Wi-Fi", !!s.ip, s.ip?"Collegata":"Assente")];
  if(s.zigbee!==null) righe.push(riga("📡","Zigbee","La chiavetta che parla con i dispositivi",s.zigbee,s.zigbee?"In funzione":"Fermo"));
  righe.push(riga("🌐","Internet","Serve per Telegram e l'ora esatta",s.internet,s.internet===null?"Controllo...":s.internet?"Collegato":"Assente"));
  if(dati.dispositivi.length) righe.push(riga("💡","Dispositivi", fuori.length?"Non rispondono: "+fuori.map(d=>d.nome).join(", "):dati.dispositivi.length+" in tutto",
    !fuori.length, fuori.length?fuori.length+" offline":"Tutti online"));
  r.replaceChildren(...righe);
}
function paginaSistema(){
  if($("#salute")) return;
  const r = el("div","","riquadro"); r.id = "salute"; r.style.marginTop = "0"; $("#vista").append(r);
}
// le scritte di esito spariscono da sole dopo 6 secondi; restano mentre il lavoro e in corso, gli errori finche non li chiudi
const avvisiVisti = {};
function avvisoBreve(id, testo, inCorso){
  let v = avvisiVisti[id];
  const ricorda = chiuso => {try{chiuso ? localStorage.setItem("chiuso-"+id, chiuso) : localStorage.removeItem("chiuso-"+id)}catch(e){}};
  if(!v || v.testo!==testo){
    let gia = ""; try{gia = localStorage.getItem("chiuso-"+id)}catch(e){}
    if(v) clearTimeout(v.timer);
    v = avvisiVisti[id] = {testo:testo, chiuso:!!testo && gia===testo, timer:0};
  }
  if(inCorso){clearTimeout(v.timer); v.timer = 0; v.chiuso = false; ricorda("")}
  const e = $("#"+id);
  const chiudi = () => {v.chiuso = true; ricorda(v.testo); e.replaceChildren()};
  if(!inCorso && testo && !v.chiuso && !v.timer && !/fallit|errore/i.test(testo)) v.timer = setTimeout(chiudi, 6000);
  const mostra = v.chiuso ? "" : testo, chiave = mostra+"|"+!!inCorso;
  if(e.dataset.chiave===chiave && (e.childElementCount>0)===!!mostra) return;
  e.dataset.chiave = chiave;
  if(!mostra){e.replaceChildren(); return}
  const via = el("button","✕","via-avviso"); via.type = "button"; via.setAttribute("aria-label","Chiudi il messaggio"); via.onclick = chiudi; via.hidden = !!inCorso;
  e.replaceChildren(el("span",mostra), via);
}
async function aggiorna(){
  try{
    const risposta = await fetch("/api/stato");
    if(risposta.status===401){location.href="/accesso"; return}
    dati = await risposta.json();
    scartoOra = dati.ora_locale*1000 - Date.now(); mostraOra();
    if(dati.menu && !menuInSalvataggio && !menuTrascino){
      document.documentElement.dataset.nascoste = dati.menu.nascoste.join(" ");
      document.documentElement.dataset.ordine = dati.menu.ordine.join(" "); applicaMenu()}
    statoLavori();
    $("#add").disabled = $("#addwifi").disabled = dati.pairing.in_corso;
    statoSegnale(dati.misura);
    $("#stop").hidden = !dati.pairing.in_corso;
    avvisoBreve("pair", $("#cerca").open ? "" : dati.pairing.messaggio, dati.pairing.in_corso);
    mostraRicerca();
    $("#msg").classList.remove("errore");
    avvisoBreve("msg", dati.scansione.messaggio, dati.scansione.in_corso);
    disegna(); mostraSalute(dati.salute);
  }catch(e){$("#msg").classList.add("errore"); avvisoBreve("msg","Sistema non raggiungibile",true); mostraSalute(null)}
  clearTimeout(prossimoGiro); prossimoGiro = setTimeout(aggiorna, 2000);
}
function mostraTrovati(trovati){
  if(!trovati.length || document.querySelector("dialog[open]")) return;
  const lista = el("div","","trovati");
  const gruppo = (titolo, elenco) => {
    if(!elenco.length) return;
    lista.append(el("h4",titolo), ...elenco.sort((a,b)=>a.nome.localeCompare(b.nome)).map(x=>{const r = el("div"); r.append(el("span",x.nome), el("small",x.ip)); return r}));
  };
  const noti = trovati.filter(x=>x.id), stanze = dati.stanze.stanze;
  for(const z of stanze) gruppo(z.nome, noti.filter(x=>stanzaDi(x.id)===z));
  gruppo(stanze.length ? "Senza stanza" : "Dispositivi", noti.filter(x=>!stanzaDi(x.id)));
  gruppo("Nuovi (premi Sincronizza)", trovati.filter(x=>!x.id));
  finestrella({titolo:"Wi-Fi trovati", testo:"I dispositivi Zigbee non compaiono qui.", ok:"Chiudi", annulla:null, extra:lista});
}
const LAVORI = {
  sync:{nome:"Sincronizza", durante:"Sincronizzo...", fatto:"✓ Sincronizzato", url:"/api/sincronizza"},
  scan:{nome:"Scansiona", durante:"Scansiono...", fatto:"✓ Scansionato", url:"/api/scansione"}};
function gira(id){
  const L = LAVORI[id], b = $("#"+id);
  clearTimeout(L.ritorno); L.gira = true; L.da = Date.now();
  b.disabled = true; b.replaceChildren(el("span","","gira"), L.durante);
}
function statoLavori(){
  const s = dati.scansione, occupato = s.in_corso || Object.values(LAVORI).some(L=>L.gira);
  for(const [id,L] of Object.entries(LAVORI)){
    const b = $("#"+id);
    if(s.in_corso && s.tipo===id && !L.gira) gira(id);
    // finito: il cerchietto resta almeno un attimo, poi la spunta per qualche secondo
    else if(L.gira && !L.invio && !(s.in_corso && s.tipo===id) && Date.now()-L.da>1200){
      L.gira = false;
      b.replaceChildren(s.messaggio.includes("fallita") ? "Non riuscito" : L.fatto);
      if(id==="scan" && !s.messaggio.includes("fallita")) mostraTrovati(s.trovati||[]);
      L.ritorno = setTimeout(()=>b.replaceChildren(L.nome), 3000);
    }
    b.disabled = L.gira || occupato && (s.in_corso || id!==s.tipo) || (id==="sync" && dati.pairing.in_corso);
  }
}
for(const [id,L] of Object.entries(LAVORI)) $("#"+id).onclick = async () => {
  L.invio = true; gira(id);
  try{ await invia(L.url) }finally{ L.invio = false }
};
let chiesta = null;      // numero della misura chiesta da qui, per dire com'e andata
function statoSegnale(m){
  const b = $("#segnale");
  b.disabled = m.in_corso;
  if(m.in_corso !== b.classList.contains("misura")){
    b.classList.toggle("misura", m.in_corso);
    b.replaceChildren(...(m.in_corso ? [el("span","","gira"),"Misuro..."] : ["Segnale"]));
  }
  if(chiesta!==null && m.numero>chiesta){chiesta = null; avvisa("Segnale", m.messaggio)}
}
$("#segnale").onclick = () => {
  chiesta = dati.misura.numero;
  statoSegnale({in_corso:true, numero:chiesta});
  invia("/api/segnale");
};
$("#add").onclick = () => {
  if(!dati) return;
  const gateway = dati.dispositivi.filter(d=>d.tipo==="Gateway").sort((a,b)=>b.ok-a.ok);
  const scegli = (testo, sotto, buono, ident, via) => {
    const b = el("button",testo,"btn scelta "+(buono?"ok":"no"));
    if(sotto) b.append(el("small",sotto));
    b.onclick = () => {$("#scelta").close(); cercaCon(ident, via)};
    return b;
  };
  const inOrdine = [...gateway.filter(g=>g.z2m), ...gateway.filter(g=>!g.z2m)];
  $("#elenco").replaceChildren(...inOrdine.flatMap((g,n)=>{
    const male = g.nota+": il nuovo dispositivo potrebbe non essere controllabile da qui";
    if(!g.z2m) return [...(n && inOrdine[n-1].z2m ? [el("h4","Altri gateway")] : []), scegli(g.nome, g.ok?"In comunicazione":male, g.ok, g.id, "")];
    // come in Zigbee2MQTT: tutta la rete, la sola chiavetta, oppure un ripetitore preciso
    const ripetitori = dati.dispositivi.filter(d=>d.ripetitore).sort((x,y)=>x.nome.localeCompare(y.nome));
    return [el("h4",g.nome),
      scegli("Automatico", g.ok?"Tutta la rete: chiavetta e ripetitori (consigliato)":male, g.ok, g.id, ""),
      scegli("Solo la chiavetta", "Il dispositivo si abbina direttamente, mettilo vicino", g.ok, g.id, "coordinator"),
      ...ripetitori.map(r=>scegli("Solo tramite "+r.nome, r.ok?"Fa da ripetitore":"Non risponde", r.ok, g.id, r.id))];
  }));
  if(!gateway.length) $("#elenco").append(el("p","Nessun gateway: premi Sincronizza."));
  $("#scelta").showModal();
};
const STATI_NUOVO = {leggo:["Lo sto leggendo...","allerta"], pronto:["Aggiunto ✓","si"], ignoto:["Non riconosciuto","ko"]};
function mostraRicerca(){
  const p = dati.pairing; if(!$("#cerca").open) return;
  $("#cerca-stato").classList.toggle("fermo", !p.in_corso);
  $("#cerca-stato span").textContent = p.messaggio;
  $("#cerca-fine").textContent = p.in_corso ? "Ferma la ricerca" : "Chiudi";
  const impronta = JSON.stringify([p.trovati, p.in_corso, p.trovati.map(x=>dati.dispositivi.some(d=>d.id==="z2m-"+x.id))]);
  if(impronta===disegnata) return;      // ridisegnare senza motivo farebbe perdere i tocchi sui tasti
  disegnata = impronta;
  $("#cerca-lista").replaceChildren(...p.trovati.map(x=>{
    const r = el("div","","nuovo"), [scritta, classe] = STATI_NUOVO[x.stato];
    r.append(el("span",x.nome), el("span",scritta,"stato-d "+classe), el("small",x.id,"indirizzo"));
    if(dati.dispositivi.some(d=>d.id==="z2m-"+x.id) && x.stato!=="leggo") r.append(bottone("✎ Nome","",()=>rinomina("z2m-"+x.id, x.nome)));
    return r;
  }));
  if(!p.trovati.length) $("#cerca-lista").append(el("div", p.in_corso?"Ancora nessun dispositivo.":"Nessun dispositivo trovato.","muto"));
}
let disegnata = "";
async function seguiRicerca(){           // mentre la finestra e aperta si aggiorna ogni secondo
  while($("#cerca").open){ await aggiorna(); await new Promise(f=>setTimeout(f,1000)) }
}
async function cercaCon(ident, via){
  const r = await invia("/api/pairing",{id:ident, via:via||""});
  if(!r.ok){const j = await r.json().catch(()=>({})); avvisa("Non disponibile", j.detail || "Errore"); return}
  disegnata = ""; $("#cerca-lista").replaceChildren(); $("#cerca").showModal(); seguiRicerca();
}
$("#cerca-fine").onclick = () => {if(dati.pairing.in_corso) invia("/api/pairing/annulla"); else $("#cerca").close()};
$("#cerca").addEventListener("cancel", ()=>{if(dati.pairing.in_corso) invia("/api/pairing/annulla")});     // tasto Esc
$("#cerca").addEventListener("close", ()=>aggiorna());
$("#addwifi").onclick = () => $("#wifi").showModal();
// ------- Shelly
let shellyVisto = "", shellyGiro = null, shellyScelto = "";
async function cercaShelly(){
  shellyScelto = shellyVisto = ""; $("#shelly-modulo").replaceChildren();
  await chiedi("/api/shelly/cerca",{},"Shelly"); seguiShelly();
}
async function seguiShelly(){
  clearTimeout(shellyGiro);
  if(!$("#shelly").open) return;
  const s = await fetch("/api/shelly",{cache:"no-store"}).then(x=>x.json()).catch(()=>null);
  if(s) disegnaShelly(s);
  shellyGiro = setTimeout(seguiShelly, 1500);
}
function disegnaShelly(s){
  $("#shelly-stato .rotella").hidden = !s.in_corso;
  $("#shelly-stato span").textContent = s.messaggio;
  $("#shelly-stato").classList.toggle("errore", s.errore);
  $("#shelly-ancora").disabled = s.in_corso;
  for(const b of $("#shelly").querySelectorAll(".fai")) b.disabled = s.in_corso;
  const impronta = JSON.stringify([s.trovati, s.nuovi, s.wifi]);
  if(impronta===shellyVisto) return;
  shellyVisto = impronta;
  const lista = $("#shelly-lista"), pezzi = [];
  const riga = (testo, sotto, tasto) => {const r = el("div","","scelta-d"), t = el("span",testo); t.append(el("small",sotto)); r.append(t, tasto); return r};
  for(const x of s.trovati){
    const b = bottone(x.aggiunto?"Già aggiunto":"Aggiungi","giallo",async()=>{
      if(await chiedi("/api/shelly/aggiungi",{mac:x.mac},"Shelly")){await aggiorna(); seguiShelly()}
    });
    b.disabled = x.aggiunto; pezzi.push(riga(x.nome, "In rete, "+x.ip, b));
  }
  for(const ssid of s.nuovi){
    const b = bottone("Configura","giallo",()=>moduloShelly(ssid, s.reti)); b.classList.add("fai");
    pezzi.push(riga(ssid, "Nuovo, da configurare", b));
  }
  if(!s.wifi) pezzi.push(el("div","Per trovare anche gli Shelly nuovi va abilitato il Wi-Fi del sistema: copia il nuovo abilita-sistema.sh e lancia: sudo bash abilita-sistema.sh","muto"));
  else if(!s.in_corso && !s.nuovi.length) pezzi.push(el("div","Per uno Shelly nuovo: alimentalo, aspetta un minuto e premi «Cerca di nuovo».","muto"));
  lista.replaceChildren(...pezzi);
}
function moduloShelly(ssid, reti){
  shellyScelto = ssid;
  const m = el("div","","modulo"), rete = el("input"), elenco = el("datalist"), pw = el("input");
  rete.setAttribute("list","shelly-reti"); elenco.id = "shelly-reti"; rete.maxLength = 32; rete.value = reti[0]||"";
  elenco.append(...reti.map(n=>{const o = el("option"); o.value = n; return o}));
  pw.type = "password"; pw.maxLength = 63; pw.autocomplete = "off";
  const vai = bottone("Collega "+ssid,"giallo",async()=>{
    if(await chiedi("/api/shelly/collega",{ssid:ssid, rete:rete.value, password:pw.value},"Shelly")){$("#shelly-modulo").replaceChildren(); seguiShelly()}
  });
  vai.classList.add("fai");
  m.append(campo("Nome del Wi-Fi di casa (2,4 GHz)",rete), elenco, campo("Password del Wi-Fi",pw), vai);
  $("#shelly-modulo").replaceChildren(m); pw.focus();
}
$("#addshelly").onclick = () => {$("#shelly").showModal(); cercaShelly()};
$("#shelly-ancora").onclick = cercaShelly;
$("#shelly-fine").onclick = () => {$("#shelly-modulo").replaceChildren(); $("#shelly").close(); aggiorna()};
$("#wifi-no").onclick = () => $("#wifi").close();
$("#wifi-si").onclick = async () => {
  $("#wifi").close();
  const r = await invia("/api/wifi");
  if(!r.ok){const j = await r.json().catch(()=>({})); avvisa("Non disponibile", j.detail || "Errore")}
};
$("#chiudi").onclick = () => $("#scelta").close();
$("#stop").onclick = () => invia("/api/pairing/annulla");
// se sul telefono la Dashboard e nascosta si apre sulla prima voce visibile
const primaVoce = [...document.querySelectorAll("#voci-menu button[data-p]")].find(b=>!b.hidden);
if(TOCCO) pagina = "termostato";
if(!TOCCO && primaVoce && tocco.matches && nascoste().includes(pagina)) primaVoce.click(); else disegna();
aggiorna();
if(!TOCCO) caricaCloud().then(async()=>{       // la guida Tuya si apre da sola solo se non c'e ancora nessun dispositivo
  if(!cloudInfo || cloudInfo.configurato) return;
  const s = await (await fetch("/api/stato")).json();
  if(!s.dispositivi.length) vaiA("impostazioni");
});
</script></body></html>"""
PAGINA = PAGINA.replace("//__CLICK__", CLICK_JS)


@app.get("/", response_class=HTMLResponse)
def pagina(richiesta: Request = None):
    return sul_monitor(vesti(PAGINA), richiesta)


def sul_monitor(testo, richiesta):
    """Sul monitor alle pagine si aggiungono tastiera a schermo, tasto per tornare indietro e uscita automatica."""
    if da_app(richiesta) and not di_schermo(richiesta):
        return con_tema_monitor(testo).replace("</body></html>", APP_PANNELLO + "</body></html>")
    if not di_schermo(richiesta):
        return testo
    return stile_di_sempre(con_tema_monitor(testo)).replace("</body></html>", DENTRO_EXTRA.replace("//__CLICK__", CLICK_JS) + "</body></html>")



def converti_umidita():
    """Fino alla 0.0.65 l'umidita Zigbee era salvata senza decimali: porta i dati gia salvati ai decimi."""
    righe = leggi_json(FILE_Z2M, [])
    vecchie = {d["id"] for d in righe
               if (d.get("mapping") or {}).get("103", {}).get("values", {}).get("scale") == 0}
    if not vecchie:
        return
    memoria = leggi_json(FILE_STATI, {})
    for ident in vecchie:
        dps = memoria.get(ident, {}).get("dps", {})
        if "103" in dps:
            dps["103"] *= 10
    regole = leggi_json(FILE_AUTOMAZIONI, [])
    for r in regole:
        c = r.get("cond") or {}
        if r.get("sensore") in vecchie and c.get("dp") == "103" and c.get("tipo") == "numero":
            c["scala"] = 1
    for d in righe:
        if d["id"] in vecchie:
            d["mapping"]["103"]["values"]["scale"] = 1
            d["z2m"]["leggi"]["humidity"][2] = 10
    FILE_STATI.write_text(json.dumps(memoria), encoding="utf-8")
    FILE_AUTOMAZIONI.write_text(json.dumps(regole, indent=2), encoding="utf-8")
    FILE_Z2M.write_text(json.dumps(righe), encoding="utf-8")      # per ultimo: fa da segno "gia fatto"


if __name__ == "__main__":
    if applica_ripristino():
        print("Ripristino applicato", flush=True)
    converti_umidita()
    registro.extend(leggi_json(FILE_REGISTRO, []))
    if not EVENTI.exists() and registro:     # prima volta: i giorni gia registrati entrano nell'archivio
        archivia(registro)
    riavvio = leggi_allarme()
    if riavvio["stato"]["modo"]:
        annota("allarme", f"Sistema riavviato con l'allarme inserito · modalità {nome_modo(riavvio, riavvio['stato']['modo'])}",
               colore_modo(riavvio, riavvio["stato"]["modo"]))
    annota("avvisi", f"Pannello avviato (versione {VERSIONE})")
    threading.Thread(target=segui_registro, daemon=True).start()
    automazioni.extend(leggi_json(FILE_AUTOMAZIONI, []))
    threading.Thread(target=motore, daemon=True).start()
    segnali.update(leggi_json(FILE_SEGNALI, {}))
    (CARTELLA / "fritzbox.json").unlink(missing_ok=True)   # non serve piu: conteneva una password
    threading.Thread(target=segui_segnali, daemon=True).start()
    threading.Thread(target=segui_z2m, daemon=True).start()
    shelly.start()
    salvato = leggi_json(FILE_TERMOSTATO, {})
    termostato.update(salvato)
    sistema_termostato(salvato)
    threading.Thread(target=segui_email, daemon=True).start()
    threading.Thread(target=segui_allarmi, daemon=True).start()
    threading.Thread(target=segui_allarme, daemon=True).start()
    threading.Thread(target=segui_termostato, daemon=True).start()
    try:
        avvia_connessioni()      # subito, con gli indirizzi gia noti
    except Exception as e:
        print("Elenco salvato non caricato:", e, flush=True)
    avvia_scansione()
    chiudi_schermo_vecchio()
    uvicorn.run(app, host="0.0.0.0", port=PORTA, log_level="warning", timeout_graceful_shutdown=3)
    salva_registro()
