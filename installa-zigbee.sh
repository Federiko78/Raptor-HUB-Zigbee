#!/bin/bash
# Installa Mosquitto e Zigbee2MQTT per la chiavetta ConBee II. Si lancia con:
#   cd ~/Raptor-Hub && sudo bash installa-zigbee.sh
set -euo pipefail

Z2M_VERSIONE=2.14.4
CARTELLA=/opt/zigbee2mqtt
CONFIG=$CARTELLA/data/configuration.yaml
SWAP=/var/tmp/swap-zigbee

errore() { echo; echo "ERRORE: $*" >&2; exit 1; }
passo() { echo; echo "=== $* ==="; }
trap 'echo; echo "Installazione interrotta alla riga $LINENO: copia le ultime righe qui sopra e mandamele."' ERR
trap 'if [ -e "$SWAP" ]; then swapoff "$SWAP" 2>/dev/null || true; rm -f "$SWAP"; fi' EXIT

[ "$(id -u)" = 0 ] || errore "lancia con sudo: sudo bash installa-zigbee.sh"
UTENTE=${SUDO_USER:-admin}
id "$UTENTE" >/dev/null 2>&1 || errore "utente $UTENTE inesistente"

passo "Controlli"
CHIAVETTA=$(ls /dev/serial/by-id/*ConBee_II* 2>/dev/null | head -n1 || true)
[ -n "$CHIAVETTA" ] || errore "ConBee II non trovata: controlla che sia inserita"
if systemctl is-active --quiet deconz 2>/dev/null; then errore "deCONZ sta usando la chiavetta: va fermato prima"; fi
case "$(dpkg --print-architecture)" in
  arm64) ARCH=arm64 ;;
  armhf) ARCH=armv7l ;;
  *) errore "architettura non prevista: $(dpkg --print-architecture)" ;;
esac
LIBERI=$(df -Pm /opt | awk 'NR==2{print $4}')
[ "$LIBERI" -ge 3000 ] || errore "servono almeno 3 GB liberi sulla scheda (ora ${LIBERI} MB)"
echo "Chiavetta: $CHIAVETTA"
echo "Sistema: $ARCH, spazio libero ${LIBERI} MB"

passo "Programmi di base e Mosquitto"
apt-get update
apt-get install -y mosquitto git make g++ gcc curl xz-utils libsystemd-dev openssl
systemctl enable --now mosquitto

passo "Node.js 22"
if ! command -v /usr/local/bin/node >/dev/null || [ "$(/usr/local/bin/node -p 'process.versions.node.split(".")[0]')" != 22 ]; then
  TMP=$(mktemp -d)
  BASE=https://nodejs.org/dist/latest-v22.x
  curl -fsSL "$BASE/SHASUMS256.txt" -o "$TMP/SHASUMS256.txt"
  FILE=$(awk -v a="linux-$ARCH.tar.xz" 'index($2,a){print $2; exit}' "$TMP/SHASUMS256.txt")
  [ -n "$FILE" ] || errore "Node.js per $ARCH non trovato"
  curl -fL --progress-bar "$BASE/$FILE" -o "$TMP/$FILE"
  (cd "$TMP" && grep " $FILE\$" SHASUMS256.txt | sha256sum -c -)
  tar -xJf "$TMP/$FILE" -C /usr/local --strip-components=1 --no-same-owner
  rm -rf "$TMP"
fi
export PATH=/usr/local/bin:$PATH
echo "Node $(node -v)"

passo "Zigbee2MQTT $Z2M_VERSIONE"
if [ ! -d "$CARTELLA/.git" ]; then
  git clone --depth 1 --branch "$Z2M_VERSIONE" https://github.com/Koenkk/zigbee2mqtt.git "$CARTELLA"
fi
PNPM=$(node -p "require('$CARTELLA/package.json').packageManager.split('+')[0]")
npm install -g "$PNPM"
chown -R "$UTENTE": "$CARTELLA"

# il 3B+ ha poca memoria: un po' di memoria su scheda solo per la compilazione
if [ "$(awk '/SwapTotal/{print $2}' /proc/meminfo)" -lt 1500000 ] && [ ! -e "$SWAP" ]; then
  dd if=/dev/zero of="$SWAP" bs=1M count=1024 status=none
  chmod 600 "$SWAP"; mkswap "$SWAP" >/dev/null; swapon "$SWAP"
fi
passo "Compilazione: sul 3B+ puo' richiedere anche 15-30 minuti, non chiudere PuTTY"
runuser -u "$UTENTE" -- env PATH="$PATH" CI=true NODE_OPTIONS=--max-old-space-size=768 \
  bash -c "cd $CARTELLA && rm -rf node_modules dist tsconfig.tsbuildinfo && pnpm install --frozen-lockfile && pnpm run build"

passo "Configurazione"
if [ ! -s "$CONFIG" ]; then
  mkdir -p "$CARTELLA/data"
  ( umask 077; cat > "$CONFIG" <<FINE
version: 5
mqtt:
  base_topic: zigbee2mqtt
  server: mqtt://localhost:1883
serial:
  port: $CHIAVETTA
  adapter: deconz
frontend:
  enabled: true
  port: 8080
  auth_token: $(openssl rand -hex 8)
homeassistant:
  enabled: false
advanced:
  channel: 15
  network_key: GENERATE
  pan_id: GENERATE
  ext_pan_id: GENERATE
FINE
  )
else
  echo "Configurazione gia' presente: la lascio com'e'."
fi
chown -R "$UTENTE": "$CARTELLA/data"

# via un eventuale file vuoto o blocco (masked) rimasto da un tentativo precedente
rm -f /etc/systemd/system/zigbee2mqtt.service
cat > /etc/systemd/system/zigbee2mqtt.service <<FINE
[Unit]
Description=Zigbee2MQTT
After=network.target mosquitto.service
Wants=mosquitto.service

[Service]
User=$UTENTE
SupplementaryGroups=dialout
WorkingDirectory=$CARTELLA
Environment=NODE_ENV=production
Environment=Z2M_ONBOARD_NO_SERVER=1
ExecStart=/usr/local/bin/node index.js
Restart=always
RestartSec=10

[Install]
WantedBy=multi-user.target
FINE
[ -s /etc/systemd/system/zigbee2mqtt.service ] || errore "il file del servizio e' vuoto: controlla la scheda SD"
sync                     # subito sulla scheda, anche se poi manca la corrente
systemctl daemon-reload
systemctl enable zigbee2mqtt
systemctl restart zigbee2mqtt

passo "Avvio (aspetto un minuto)"
sleep 60
journalctl -u zigbee2mqtt -n 25 --no-pager || true
echo
if systemctl is-active --quiet zigbee2mqtt && curl -fs -m 10 -o /dev/null http://localhost:8080; then
  echo "FATTO. Apri  http://$(hostname -I | awk '{print $1}'):8080"
  echo "Per leggere la parola d'accesso (non mandarla a nessuno):"
  echo "  grep auth_token $CONFIG"
else
  echo "Zigbee2MQTT non risponde ancora: copia le righe qui sopra e mandamele."
fi
