# Raptor Hub Zigbee

Pannello di casa per **Raspberry Pi**: dispositivi **Zigbee** (chiavetta ConBee II con Zigbee2MQTT), **Tuya** e **Shelly** in un'unica pagina web, usabile da PC, telefono e touchscreen HDMI o DSI.

> Stato: in sviluppo attivo, provato su Raspberry Pi 3B+ con Raspberry Pi OS Lite (Trixie).

## Cosa fa

- Luci, prese, relè, sensori, contatti, movimento, vibrazione e tasti senza fili.
- **Termostato** a stanze con fasce orarie, valvole termostatiche e comando caldaia.
- **Automazioni** e **scenari**, anche con alba e tramonto.
- **Allarme** con ritardi, PIN, sirena e avvisi su telefono (Telegram, ntfy, email).
- **Consumi** con Shelly EM: grafici, storico e file CSV.
- Schermo **touch HDMI o DSI** (Waveshare 10,1", verticale o orizzontale) a tutto schermo, con salvaschermo: anche l'orologio con le stanze in basso, che si accendono e spengono con un tocco.
- Registro eventi, backup cifrato (anche su chiavetta USB), accesso da fuori casa con Tailscale.

## Installazione

Serve:

- un **Raspberry Pi 3B+** o superiore, microSD da 16 GB o più;
- la chiavetta **ConBee II** (per lo Zigbee);
- una rete con accesso a Internet.

### 1. Sistema operativo

Con **Raspberry Pi Imager** scrivi **Raspberry Pi OS Lite (Trixie)**. Nelle impostazioni dell'Imager scegli nome utente e password (per esempio utente `admin`), attiva **SSH** e, se serve, il Wi-Fi.

### 2. Primo avvio

Inserisci la microSD e la **ConBee II**, accendi e aspetta un paio di minuti. Trova l'indirizzo del Raspberry nell'elenco dei dispositivi del router e collegati con **PuTTY**.

### 3. Installazione (un solo comando)

Con il tuo utente, non come root:

```sh
curl -fsSL https://raw.githubusercontent.com/Federiko78/Raptor-HUB-Zigbee/main/bootstrap.sh | sudo sh
```

Sul 3B+ la compilazione di Zigbee2MQTT può richiedere **30 minuti o più**: non chiudere PuTTY. Se la ConBee II non è inserita, il pannello si installa lo stesso; la parte Zigbee si aggiunge dopo:

```sh
cd ~/Raptor-Hub && sudo bash installa-zigbee.sh
```

### 4. Primo accesso

Apri `http://IP-DEL-RASPBERRY:60000` e scegli la password del pannello (almeno 6 caratteri). I dispositivi Zigbee si aggiungono dalla Dashboard con **Aggiungi Zigbee**.

Per lo **schermo touch HDMI** il comando da lanciare è scritto nel pannello, in **Impostazioni → Uscita video**.
Per il monitor **DSI** il comando finisce con `--installa-schermo --dsi`: va lanciato solo con il monitor collegato, poi si riavvia (`sudo reboot`). Per annullare: `--senza-dsi`.
Lo stesso comando mette anche il logo al posto delle scritte di Linux all'accensione, al riavvio e allo spegnimento (poi `sudo reboot`); con `--avvio-normale` in fondo tornano le scritte.

## Wi-Fi e prima installazione senza cavo

Prepara la microSD a casa tua (passi 1-4). Quando la Raspberry si accende senza cavo LAN e senza una rete Wi-Fi che conosce:

1. dopo un paio di minuti compare la rete **RaptorHub-XXXX**, password **12345678**;
2. collegati col telefono: si apre la pagina di scelta del Wi-Fi (altrimenti apri `http://10.42.0.1:60000/wifi`);
3. scegli la rete del cliente e scrivi la password. La rete RaptorHub sparisce e Raptor Hub entra in quella del cliente.

Dalla rete RaptorHub si può solo scegliere il Wi-Fi, non usare il pannello. La password 12345678 è nota a chiunque legga qui: cambiala in **Impostazioni → Rete → Rete di Raptor Hub**. Nella stessa pagina c'è **Cambia rete Wi-Fi**; se il collegamento non riesce resta la rete di prima.

## App Android

La vista del monitor a tutto schermo su telefono e tablet, in verticale e in orizzontale. Funziona con il Wi-Fi di casa e, fuori casa, con l'indirizzo di Tailscale.

1. Dal telefono scarica [RaptorHub.apk](https://github.com/Federiko78/Raptor-HUB-Zigbee/raw/main/android/RaptorHub.apk) e aprilo (Android chiede di consentire l'installazione).
2. Scrivi l'indirizzo della Raspberry, poi la password del pannello: la chiede solo la prima volta.

**Aggiornare l'app** (dalla versione 1.11): rotellina → **Aggiorna l'app**. L'app legge da questo repository se c'è una versione nuova e la fa scaricare dal browser; poi si apre il file e si conferma l'installazione. L'app non installa niente da sola: un'app fuori dal Play Store che lo fa viene bloccata da Google Play Protect. Serve internet e che il repository sia pubblico.

Serve Raptor Hub 0.2.31 o successivo. La rotellina apre il pannello completo e le impostazioni dell'app. Dallo screensaver si entra tenendo premuto un secondo e mezzo.

**Allarme sul telefono.** Nel pannello, Impostazioni → Notifiche → Allarme che suona, si sceglie come arriva: *Solo Tailscale* (dalla Raspberry all'app), *ntfy + Tailscale* (all'app tramite il servizio ntfy.sh) oppure *App ntfy*. Con le prime due l'app resta in ascolto e suona anche a schermo spento: alla prima apertura consenti le notifiche e l'esclusione dal risparmio batteria. Non è un sistema di allarme certificato.

## Aggiornamento

**Dal pannello:** Manutenzione → **Cerca aggiornamento** → **Installa e riavvia**. La versione nuova viene presa direttamente da questo repository, controllata e installata. Serve che il repository sia pubblico.

**Da PuTTY** (serve se cambiano anche le librerie o le funzioni di sistema):

```sh
cd ~/Raptor-Hub && sudo bash update.sh
```

Lo script scarica l'ultima versione, controlla i file e riavvia il pannello. Se la versione nuova non parte, rimette quella di prima. **Non tocca** password, dispositivi, automazioni, allarme e consumi.

La versione è scritta in basso a destra nel pannello.

## Dove stanno le cose

| Cosa | Dove |
|---|---|
| Pannello | `~/casahub.py`, servizio `casahub` |
| Dati e impostazioni | file `.json` nella stessa cartella |
| Progetto scaricato | `~/Raptor-Hub` |
| Zigbee2MQTT | `/opt/zigbee2mqtt`, porta 8080 |

## Sicurezza

- **Non aprire sul router le porte 60000 e 8080.** Da fuori casa usa la VPN (Tailscale), dal pannello.
- L'allarme **non è un impianto certificato**.
- Per collegare relè e interruttori alla rete elettrica, togli prima corrente dal quadro.
- Non caricare mai su GitHub i file di un impianto (`*.json`, backup): contengono chiavi e password.

## Licenza

Nessuna licenza, per scelta: il codice è visibile ma senza licenza non è concesso a terzi di copiarlo, modificarlo o riusarlo. I componenti di terze parti sono in [`LICENZE-TERZE.md`](LICENZE-TERZE.md).

Se modifichi un file del progetto, rigenera `SHA256SUMS`, altrimenti l'installazione si ferma al controllo:

```sh
sha256sum casahub.py abilita-sistema.sh installa-zigbee.sh install.sh update.sh bootstrap.sh requirements.txt > SHA256SUMS
```
