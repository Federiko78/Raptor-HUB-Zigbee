#!/bin/sh
# Raptor Hub Zigbee - installazione da zero su un Raspberry appena preparato
# (Raspberry Pi OS Lite, collegato a Internet).
#
# Con il tuo utente (non root), da PuTTY:
#   curl -fsSL https://raw.githubusercontent.com/Federiko78/Raptor-HUB---Zigbee/main/bootstrap.sh | sudo sh
#
# Installa git, scarica il progetto in ~/Raptor-Hub e lancia install.sh. Si puo rilanciare.
# Variabili facoltative:  RAPTOR_BRANCH (predefinito: main)   RAPTOR_REPO
#
# Tutto e dentro main(): la shell legge lo script da una pipe e deve averlo tutto prima di partire.
set -eu

die() { printf '\nERRORE: %s\n' "$*" >&2; exit 1; }

main() {
  REPO=${RAPTOR_REPO:-https://github.com/Federiko78/Raptor-HUB---Zigbee.git}
  BRANCH=${RAPTOR_BRANCH:-main}
  [ "$(id -u)" -eq 0 ] || die 'Lancialo con sudo:  curl ... | sudo sh'
  UTENTE=${SUDO_USER:-}
  [ -n "$UTENTE" ] && [ "$UTENTE" != root ] || die 'Entra con il tuo utente (per esempio admin) e usa sudo, non accedere come root.'
  CASA=$(getent passwd "$UTENTE" | cut -d: -f6)
  DEST=$CASA/Raptor-Hub
  case "$BRANCH" in ''|*[!A-Za-z0-9._/-]*) die "Nome ramo non valido: $BRANCH" ;; esac

  printf '\n== Pacchetti di base ==\n'
  apt-get update
  apt-get install -y --no-install-recommends git ca-certificates || die 'Installazione di git non riuscita.'

  printf '\n== Download del progetto ==\n'
  if [ -d "$DEST/.git" ]; then
    runuser -u "$UTENTE" -- git -C "$DEST" fetch --depth 1 origin "$BRANCH" || die 'Aggiornamento non riuscito.'
    runuser -u "$UTENTE" -- git -C "$DEST" checkout -q -f -B "$BRANCH" FETCH_HEAD || die 'Aggiornamento non riuscito.'
  elif [ -e "$DEST" ]; then
    die "$DEST esiste ma non e una copia del progetto: spostala o cancellala."
  else
    runuser -u "$UTENTE" -- git clone --depth 1 --branch "$BRANCH" "$REPO" "$DEST" || die 'Download non riuscito.'
  fi

  cd "$DEST"
  exec bash ./install.sh </dev/null
}

main "$@"
