package it.raptorhub.app;

import android.content.BroadcastReceiver;
import android.content.Context;
import android.content.Intent;

/** Rimette in ascolto il telefono dopo il riavvio, dopo un aggiornamento e al controllo periodico. */
public class BootReceiver extends BroadcastReceiver {
    @Override public void onReceive(Context c, Intent i) {
        if (!Avvisi.vuole(c)) return;
        if (AvvisiService.CONTROLLA.equals(i.getAction())) {
            try { c.startService(new Intent(c, AvvisiService.class).setAction(AvvisiService.CONTROLLA)); return; }
            catch (RuntimeException fermato) { }        // il servizio non c'e piu: lo si riavvia
        }
        Avvisi.avvia(c);
    }
}
