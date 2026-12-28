#!/bin/bash
# Raptor Hub Zigbee - installazione. Di solito la lancia bootstrap.sh; a mano:
#   cd ~/Raptor-Hub && sudo bash install.sh
# Si puo rilanciare: non sovrascrive un pannello gia installato (per quello c'e update.sh) ne i tuoi dati.
set -euo pipefail

passo() { echo; echo "=== $* ==="; }
errore() { echo; echo "ERRORE: $*" >&2; exit 1; }
trap 'echo; echo "Installazione interrotta alla riga $LINENO: copia le ultime righe qui sopra."' ERR

[ "$(id -u)" = 0 ] || errore "lancia con sudo: sudo bash install.sh"
UTENTE=${SUDO_USER:-}
[ -n "$UTENTE" ] && [ "$UTENTE" != root ] || errore "entra con il tuo utente e usa sudo, non accedere come root"
CASA=$(getent passwd "$UTENTE" | cut -d: -f6)
GRUPPO=$(id -gn "$UTENTE")
QUI=$(cd "$(dirname "$0")" && pwd)
AMBIENTE=$CASA/casa

passo "Controlli"
. /etc/os-release
case "${VERSION_CODENAME:-}" in
  trixie) ;;
  bookworm) echo "Attenzione: provato su Trixie; su Bookworm non e stato collaudato." ;;
  *) errore "serve Raspberry Pi OS (Trixie): questo e ${PRETTY_NAME:-sconosciuto}" ;;
esac
(cd "$QUI" && sha256sum -c --quiet SHA256SUMS) || errore "file del progetto danneggiati o modificati: rifai il download"
echo "Sistema: ${PRETTY_NAME:-} - utente: $UTENTE"

passo "Programmi di base"
apt-get update
apt-get install -y python3 python3-venv curl ca-certificates sudo

passo "Ambiente Python (qualche minuto)"
[ -x "$AMBIENTE/bin/python" ] || runuser -u "$UTENTE" -- python3 -m venv "$AMBIENTE"
runuser -u "$UTENTE" -- "$AMBIENTE/bin/pip" install --quiet --prefer-binary -r "$QUI/requirements.txt"
runuser -u "$UTENTE" -- "$AMBIENTE/bin/python" -c 'import fastapi, uvicorn, tinytuya, cryptography' \
  || errore "librerie Python non installate"

passo "Pannello"
if [ -e "$CASA/casahub.py" ]; then
  echo "Pannello gia presente: lo lascio com'e (per aggiornarlo: sudo bash update.sh)."
else
  install -m 0644 -o "$UTENTE" -g "$GRUPPO" "$QUI/casahub.py" "$CASA/casahub.py"
fi
install -d -o "$UTENTE" -g "$GRUPPO" "$CASA/aggiornamento"
# gli script che il pannello dice di lanciare da PuTTY
install -m 0644 -o "$UTENTE" -g "$GRUPPO" "$QUI/abilita-sistema.sh" "$QUI/installa-zigbee.sh" "$CASA/"

cat > /etc/systemd/system/casahub.service <<SERVIZIO
[Unit]
Description=Raptor Hub Zigbee
Wants=network-online.target
After=network-online.target

[Service]
User=$UTENTE
WorkingDirectory=$CASA
ExecStart=$AMBIENTE/bin/python $CASA/casahub.py
Environment=PYTHONUNBUFFERED=1
Restart=always
RestartSec=5

[Install]
WantedBy=multi-user.target
SERVIZIO
systemctl daemon-reload
systemctl enable casahub
systemctl restart casahub

passo "Funzioni di sistema (rete, ora, spegnimento, backup, VPN)"
SUDO_USER=$UTENTE bash "$QUI/abilita-sistema.sh" || echo "Attenzione: funzioni di sistema non abilitate; riprova con: sudo bash abilita-sistema.sh"

passo "Zigbee"
if systemctl is-enabled --quiet zigbee2mqtt 2>/dev/null; then
  echo "Zigbee2MQTT e gia installato."
elif ls /dev/serial/by-id/*ConBee_II* >/dev/null 2>&1; then
  SUDO_USER=$UTENTE bash "$QUI/installa-zigbee.sh" || { echo; echo "Il pannello funziona, ma la parte Zigbee non e completa: riprova con sudo bash installa-zigbee.sh"; }
else
  echo "Chiavetta ConBee II non inserita: salto la parte Zigbee."
  echo "Quando l'hai inserita:  cd $QUI && sudo bash installa-zigbee.sh"
fi

passo "Verifica"
IP=$(hostname -I | awk '{print $1}')
for _ in $(seq 1 30); do
  if curl -fs -m 3 -o /dev/null http://127.0.0.1:60000/accesso; then
    echo "FATTO. Apri  http://$IP:60000  e scegli la password del pannello."
    exit 0
  fi
  sleep 2
done
journalctl -u casahub -n 25 --no-pager || true
errore "il pannello non risponde sulla porta 60000"
