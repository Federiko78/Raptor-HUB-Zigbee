#!/bin/sh
# Costruisce RaptorHub.apk. Servono: aapt apksigner zipalign dalvik-exchange android-sdk-platform-23 e un JDK.
# La chiave di firma (chiave.jks, password in CHIAVE_PASSWORD) non sta nel repository.
set -eu
cd "$(dirname "$0")"
PIATTAFORMA=${PIATTAFORMA:-/usr/lib/android-sdk/platforms/android-23/android.jar}
CHIAVE=${CHIAVE:-chiave.jks}
L=$(mktemp -d)
mkdir "$L/gen"
aapt package -f -m -J "$L/gen" -M AndroidManifest.xml -S res -I "$PIATTAFORMA"
javac -nowarn -source 8 -target 8 -encoding utf-8 -classpath "$PIATTAFORMA" -d "$L/classi" src/it/raptorhub/app/*.java "$L/gen/it/raptorhub/app/R.java"
dalvik-exchange --dex --min-sdk-version=24 --output="$L/classes.dex" "$L/classi"
aapt package -f -M AndroidManifest.xml -S res -A assets -I "$PIATTAFORMA" -F "$L/senza.apk"
(cd "$L" && aapt add senza.apk classes.dex >/dev/null)
zipalign -f 4 "$L/senza.apk" "$L/allineata.apk"
apksigner sign --ks "$CHIAVE" --ks-pass env:CHIAVE_PASSWORD --min-sdk-version 24 --out RaptorHub.apk "$L/allineata.apk"
rm -rf "$L" RaptorHub.apk.idsig
echo "Fatta: $(pwd)/RaptorHub.apk"
