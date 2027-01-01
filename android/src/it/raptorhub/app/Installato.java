package it.raptorhub.app;

import android.content.BroadcastReceiver;
import android.content.Context;
import android.content.Intent;
import android.content.pm.PackageInstaller;

/** Riceve da Android come sta andando l'installazione della versione nuova. */
public class Installato extends BroadcastReceiver {
    @Override public void onReceive(Context c, Intent i) {
        int come = i.getIntExtra(PackageInstaller.EXTRA_STATUS, PackageInstaller.STATUS_FAILURE);
        if (come == PackageInstaller.STATUS_PENDING_USER_ACTION) {        // la conferma la chiede Android
            Intent conferma = i.getParcelableExtra(Intent.EXTRA_INTENT);
            if (conferma != null) MainActivity.chiediConferma(c, conferma);
            return;
        }
        if (come == PackageInstaller.STATUS_SUCCESS) return;
        String perche = come == PackageInstaller.STATUS_FAILURE_ABORTED ? "Installazione annullata."
                : come == PackageInstaller.STATUS_FAILURE_STORAGE ? "Non c'è abbastanza spazio sul telefono."
                : come == PackageInstaller.STATUS_FAILURE_CONFLICT || come == PackageInstaller.STATUS_FAILURE_INCOMPATIBLE
                ? "Questa versione non si può installare sopra quella che hai."
                : "Android non ha installato l'aggiornamento.";
        MainActivity.installazioneFallita(perche);
    }
}
