#!/bin/bash
# Raptor Hub Zigbee - aggiorna un impianto gia installato all'ultima versione su GitHub.
#   cd ~/Raptor-Hub && sudo bash update.sh
# Non tocca password, dispositivi, automazioni, allarme e consumi. Se la versione nuova non parte,
# rimette quella di prima.
set -euo pipefail

errore() { echo; echo "ERRORE: $*" >&2; exit 1; }
passo() { echo; echo "=== $* ==="; }
versione() { sed -n 's/^VERSIONE = "\([0-9.]*\)".*/\1/p' "$1" | head -n1; }

principale() {
  [ "$(id -u)" = 0 ] || errore "lancia con sudo: sudo bash update.sh"
  UTENTE=${SUDO_USER:-}
  [ -n "$UTENTE" ] && [ "$UTENTE" != root ] || errore "usa sudo dal tuo utente"
  CASA=$(getent passwd "$UTENTE" | cut -d: -f6)
  QUI=$(cd "$(dirname "$0")" && pwd)
  PY=$CASA/casa/bin/python
  [ -f "$CASA/casahub.py" ] && [ -x "$PY" ] || errore "non risulta installato: usa install.sh"
  cd "$QUI"

  if [ "${1:-}" != --scaricato ]; then
    passo "Download"
    RAMO=$(runuser -u "$UTENTE" -- git symbolic-ref --short HEAD)
    runuser -u "$UTENTE" -- git fetch --depth 1 origin "$RAMO" || errore "download non riuscito (rete?)"
    runuser -u "$UTENTE" -- git checkout -q -f -B "$RAMO" FETCH_HEAD
    exec bash "$QUI/update.sh" --scaricato      # anche questo script puo essere cambiato
  fi
  sha256sum -c --quiet SHA256SUMS || errore "file scaricati danneggiati"

  VECCHIA=$(versione "$CASA/casahub.py"); NUOVA=$(versione casahub.py)
  echo "Installata: $VECCHIA   Su GitHub: $NUOVA"
  if [ "$(printf '%s\n%s\n' "$VECCHIA" "$NUOVA" | sort -V | tail -n1)" != "$NUOVA" ]; then
    errore "quella installata e piu nuova: non torno indietro"
  fi

  passo "Librerie"
  runuser -u "$UTENTE" -- "$CASA/casa/bin/pip" install --quiet --prefer-binary -r requirements.txt

  install -m 0644 -o "$UTENTE" -g "$(id -gn "$UTENTE")" abilita-sistema.sh installa-zigbee.sh "$CASA/"

  passo "Pannello"
  if cmp -s casahub.py "$CASA/casahub.py"; then
    echo "Gia aggiornato."
  else
    runuser -u "$UTENTE" -- "$PY" -c 'import ast,sys; ast.parse(open(sys.argv[1],encoding="utf-8").read())' casahub.py \
      || errore "il file nuovo non e valido"
    cp -p "$CASA/casahub.py" "$CASA/casahub.py.prima"
    install -m 0644 -o "$UTENTE" -g "$(id -gn "$UTENTE")" casahub.py "$CASA/casahub.py"
    systemctl restart casahub
    ok=
    for _ in $(seq 1 30); do
      sleep 2
      curl -fs -m 3 -o /dev/null http://127.0.0.1:60000/accesso && { ok=1; break; }
    done
    if [ -z "$ok" ]; then
      cp -p "$CASA/casahub.py.prima" "$CASA/casahub.py"; systemctl restart casahub
      errore "la versione nuova non parte: ho rimesso la $VECCHIA"
    fi
    echo "Aggiornato alla $NUOVA."
  fi

  # l'aiutante di sistema si rifa solo se ne e uscita una versione diversa
  NUOVO_A=$(sed -n 's/^VERSIONE_AIUTANTE = \([0-9]*\).*/\1/p' abilita-sistema.sh)
  SUO_A=$(sed -n 's/^VERSIONE_AIUTANTE = \([0-9]*\).*/\1/p' /usr/local/sbin/casahub-sistema 2>/dev/null || true)
  if [ "$NUOVO_A" != "$SUO_A" ]; then
    passo "Funzioni di sistema"
    SUDO_USER=$UTENTE bash "$QUI/abilita-sistema.sh"
  fi
}

principale "$@"
exit
