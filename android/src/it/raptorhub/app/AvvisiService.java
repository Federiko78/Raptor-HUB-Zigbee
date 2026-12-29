package it.raptorhub.app;

import android.app.AlarmManager;
import android.app.Notification;
import android.app.NotificationManager;
import android.app.PendingIntent;
import android.app.Service;
import android.content.Context;
import android.content.Intent;
import android.media.AudioAttributes;
import android.media.AudioManager;
import android.media.RingtoneManager;
import android.media.MediaPlayer;
import android.net.Uri;
import android.os.Handler;
import android.os.IBinder;
import android.os.PowerManager;
import android.os.SystemClock;
import android.os.Vibrator;

/** Resta in ascolto anche con l'app chiusa e fa suonare l'allarme. */
public class AvvisiService extends Service implements Ascolto.Ospite {
    static final String SILENZIA = "it.raptorhub.app.SILENZIA", CONTROLLA = "it.raptorhub.app.CONTROLLA",
            RINFRESCA = "it.raptorhub.app.RINFRESCA";
    private static final int ASCOLTO = 1, ALLARME = 2, GUASTO = 3;
    private static final long SUONA_AL_MASSIMO = 5 * 60 * 1000, TOLLERANZA = 5 * 60 * 1000;

    static volatile String suonando;                // sigla dell'allarme che sta suonando adesso
    static volatile String titolo = "", testo = "";
    static volatile String situazione = "";         // si legge nelle impostazioni dell'app

    private final Handler mani = new Handler();
    private Ascolto ascolto;
    private Thread filo;
    private MediaPlayer sirena;
    private PowerManager.WakeLock sveglio;
    private volatile long sentito;                  // ultimo contatto riuscito
    private int ultimoStato = Ascolto.OK;
    private boolean guastoDetto;

    private final Runnable zittisci = new Runnable() {
        @Override public void run() { silenzia(); }
    };
    private final Runnable giro = new Runnable() {
        @Override public void run() { controlla(); mani.postDelayed(this, 60000); }
    };

    @Override public IBinder onBind(Intent i) { return null; }

    @Override public void onCreate() {
        super.onCreate();
        Avvisi.canale(this, "ascolto", "In ascolto", 2, true);
        Avvisi.canale(this, "allarme", "Allarme", 4, true);
        Avvisi.canale(this, "guasto", "Allarmi non ricevuti", 4, false);
        sveglio = ((PowerManager) getSystemService(POWER_SERVICE)).newWakeLock(PowerManager.PARTIAL_WAKE_LOCK, "raptor:allarme");
        sveglio.setReferenceCounted(false);
        sentito = SystemClock.elapsedRealtime();
    }

    @Override public int onStartCommand(Intent i, int opzioni, int numero) {
        startForeground(ASCOLTO, presenza());       // Android lo pretende subito
        if (!Avvisi.vuole(this)) { stopSelf(); return START_NOT_STICKY; }
        if (filo == null || !filo.isAlive()) {
            ascolto = new Ascolto(this);
            riprendi();
            filo = new Thread(ascolto, "allarmi");
            filo.start();
            mani.removeCallbacks(giro);
            mani.postDelayed(giro, 60000);
        }
        String cosa = i == null ? null : i.getAction();
        if (SILENZIA.equals(cosa)) silenzia();
        else if (CONTROLLA.equals(cosa)) controlla();
        else if (RINFRESCA.equals(cosa)) ascolto.riconnetti();
        programma();
        return START_STICKY;
    }

    @Override public void onDestroy() {
        mani.removeCallbacksAndMessages(null);
        if (ascolto != null) ascolto.chiudi();
        silenzio();
        NotificationManager n = avvisi();
        n.cancel(ALLARME);
        n.cancel(GUASTO);
        if (!Avvisi.vuole(this)) {
            ((AlarmManager) getSystemService(ALARM_SERVICE)).cancel(sentinella());
            scrivi("suona", "");
        }
        situazione = "";
        super.onDestroy();
    }

    /** Se Android ha chiuso l'app mentre suonava (e nessuno aveva premuto Silenzia), si ricomincia. */
    private void riprendi() {
        String sigla = leggi("suona");
        if (sigla.isEmpty()) { rimettiVolume(); return; }
        if (sigla.equals(leggi("zittita")) || System.currentTimeMillis() - Avvisi.scelte(this).getLong("suonaDa", 0) > 3600000) {
            rimettiVolume();
            return;                             // la sigla resta: serve a togliere la notifica al disinserimento
        }
        suona(sigla, leggi("suonaTitolo"), leggi("suonaTesto"));
    }

    private NotificationManager avvisi() { return (NotificationManager) getSystemService(NOTIFICATION_SERVICE); }

    private PendingIntent sentinella() {
        return PendingIntent.getBroadcast(this, 1, new Intent(this, BootReceiver.class).setAction(CONTROLLA),
                PendingIntent.FLAG_UPDATE_CURRENT | PendingIntent.FLAG_IMMUTABLE);
    }

    /** Anche con il telefono addormentato, ogni dieci minuti si controlla che l'ascolto sia vivo. */
    private void programma() {
        ((AlarmManager) getSystemService(ALARM_SERVICE)).setAndAllowWhileIdle(AlarmManager.ELAPSED_REALTIME_WAKEUP,
                SystemClock.elapsedRealtime() + 10 * 60 * 1000, sentinella());
    }

    private void controlla() {
        long muto = SystemClock.elapsedRealtime() - sentito;
        if (muto > 150000 && ascolto != null) ascolto.riconnetti();
        if (muto > TOLLERANZA && ultimoStato != Ascolto.OK && !guastoDetto) {
            guastoDetto = true;
            Notification.Builder b = Avvisi.notifica(this, "guasto");
            b.setContentTitle("Gli allarmi non arrivano");
            b.setContentText(situazione);
            b.setStyle(new Notification.BigTextStyle().bigText(situazione));
            b.setContentIntent(apriApp(null));
            b.setDefaults(Notification.DEFAULT_ALL);
            avvisi().notify(GUASTO, b.build());
        }
    }

    private PendingIntent apriApp(String dove) {
        Intent i = new Intent(this, MainActivity.class).addFlags(Intent.FLAG_ACTIVITY_NEW_TASK | Intent.FLAG_ACTIVITY_SINGLE_TOP);
        if (dove != null) i.putExtra("vai", dove);
        return PendingIntent.getActivity(this, dove == null ? 2 : 3, i,
                PendingIntent.FLAG_UPDATE_CURRENT | PendingIntent.FLAG_IMMUTABLE);
    }

    private Notification presenza() {
        Notification.Builder b = Avvisi.notifica(this, "ascolto");
        b.setContentTitle("Raptor Hub in ascolto");
        b.setContentText(situazione.isEmpty() ? "Se l'allarme scatta, questo telefono suona" : situazione);
        b.setContentIntent(apriApp(null));
        b.setOngoing(true);
        b.setShowWhen(false);
        b.setPriority(Notification.PRIORITY_LOW);
        return b.build();
    }

    private Notification avvisoAllarme(boolean suona) {
        Notification.Builder b = Avvisi.notifica(this, "allarme");
        b.setContentTitle(titolo);
        b.setContentText(testo);
        b.setStyle(new Notification.BigTextStyle().bigText(testo));
        b.setCategory(Notification.CATEGORY_ALARM);
        b.setVisibility(Notification.VISIBILITY_PUBLIC);
        b.setPriority(Notification.PRIORITY_MAX);
        b.setOnlyAlertOnce(!suona);
        if (suona) {
            PendingIntent pieno = PendingIntent.getActivity(this, 4, new Intent(this, AllarmeActivity.class)
                    .addFlags(Intent.FLAG_ACTIVITY_NEW_TASK), PendingIntent.FLAG_UPDATE_CURRENT | PendingIntent.FLAG_IMMUTABLE);
            b.setFullScreenIntent(pieno, true);
            b.setContentIntent(pieno);
            b.setOngoing(true);
            b.addAction(new Notification.Action.Builder(0, "Silenzia", PendingIntent.getService(this, 5,
                    new Intent(this, AvvisiService.class).setAction(SILENZIA),
                    PendingIntent.FLAG_UPDATE_CURRENT | PendingIntent.FLAG_IMMUTABLE)).build());
        } else b.setContentIntent(apriApp("allarme"));
        b.addAction(new Notification.Action.Builder(0, "Apri", apriApp("allarme")).build());
        return b.build();
    }

    // ---- quello che chiede l'ascolto (arriva dal suo filo)

    @Override public String indirizzo() { return leggi("indirizzo"); }
    @Override public String biscotto() { return Avvisi.biscotto(this); }
    @Override public String telefono() { return Avvisi.telefono(this); }
    @Override public String leggi(String chiave) { return Avvisi.scelte(this).getString(chiave, ""); }
    @Override public void scrivi(String chiave, String valore) {
        if (!valore.equals(leggi(chiave))) Avvisi.scelte(this).edit().putString(chiave, valore).commit();
    }

    @Override public void suona(final String sigla, final String nome, final String cosa) {
        sveglio.acquire(SUONA_AL_MASSIMO);
        if (!sigla.equals(leggi("suonaSigla")))
            Avvisi.scelte(this).edit().putString("suonaSigla", sigla).putString("suonaTitolo", nome)
                    .putString("suonaTesto", cosa).putLong("suonaDa", System.currentTimeMillis()).commit();
        mani.post(new Runnable() {
            @Override public void run() {
                silenzio();
                sveglio.acquire(SUONA_AL_MASSIMO);
                suonando = sigla;
                titolo = nome;
                testo = cosa;
                avvisi().cancel(ALLARME);
                avvisi().notify(ALLARME, avvisoAllarme(true));
                accendi();
                mani.postDelayed(zittisci, SUONA_AL_MASSIMO);
                if (MainActivity.visibile) startActivity(new Intent(AvvisiService.this, AllarmeActivity.class)
                        .addFlags(Intent.FLAG_ACTIVITY_NEW_TASK));
            }
        });
    }

    @Override public void ferma(String sigla) {
        mani.post(new Runnable() {
            @Override public void run() {
                silenzio();
                avvisi().cancel(ALLARME);
                if (!Avvisi.vuole(AvvisiService.this)) stopSelf();
            }
        });
    }

    @Override public void stato(final int stato) {
        if (stato == Ascolto.OK) sentito = SystemClock.elapsedRealtime();
        mani.post(new Runnable() {
            @Override public void run() {
                String prima = situazione;
                boolean diretta = leggi("via").equals("diretta");
                if (stato == Ascolto.OK) situazione = diretta ? "Collegata alla Raspberry" : "Collegata al servizio ntfy";
                else if (stato == Ascolto.ACCESSO) situazione = "Apri Raptor Hub e scrivi di nuovo la password";
                else if (stato == Ascolto.PANNELLO_VECCHIO) situazione = "Aggiorna il pannello sulla Raspberry";
                else situazione = diretta ? "Raspberry non raggiungibile: controlla Wi-Fi e Tailscale"
                        : "Servizio ntfy non raggiungibile: controlla internet";
                ultimoStato = stato;
                if (stato == Ascolto.OK && guastoDetto) { guastoDetto = false; avvisi().cancel(GUASTO); }
                if (!Avvisi.vuole(AvvisiService.this)) { stopSelf(); return; }
                if (!prima.equals(situazione)) avvisi().notify(ASCOLTO, presenza());
            }
        });
    }

    // ---- il suono, scelto nel pannello (Allarme): suono forte o suoneria delle chiamate, con o senza vibrazione

    private void accendi() {
        String come = leggi("come");
        boolean chiamata = come.equals("chiamata") || come.equals("solo_chiamata");
        if (!come.equals("vibra")) {
            if (!leggi("forte").equals("0")) alzaVolume();
            Uri telefono = null;
            if (chiamata) {
                try { telefono = RingtoneManager.getActualDefaultRingtoneUri(this, RingtoneManager.TYPE_RINGTONE); }
                catch (RuntimeException ignorata) { }
            }
            // senza suoneria del telefono (nessuna, o non leggibile) suona quella dell'app: mai in silenzio
            if (telefono == null || !parte(telefono))
                parte(Uri.parse("android.resource://" + getPackageName() + "/" + suoneria(leggi("suono"))));
        }
        if (come.equals("solo_chiamata")) return;
        Vibrator v = (Vibrator) getSystemService(Context.VIBRATOR_SERVICE);
        if (v != null) v.vibrate(new long[]{0, 700, 400}, 0,
                new AudioAttributes.Builder().setUsage(AudioAttributes.USAGE_ALARM).build());
    }

    private boolean parte(Uri cosa) {
        try {
            sirena = new MediaPlayer();
            sirena.setAudioAttributes(new AudioAttributes.Builder().setUsage(AudioAttributes.USAGE_ALARM)
                    .setContentType(AudioAttributes.CONTENT_TYPE_SONIFICATION).build());
            sirena.setDataSource(this, cosa);
            sirena.setLooping(true);
            sirena.prepare();
            sirena.start();
            return true;
        } catch (Exception e) {
            if (sirena != null) sirena.release();
            sirena = null;
            return false;
        }
    }

    private static int suoneria(String nome) {
        if (nome.equals("antifurto")) return R.raw.antifurto;
        if (nome.equals("bitonale")) return R.raw.bitonale;
        if (nome.equals("trillo")) return R.raw.trillo;
        if (nome.equals("squillo")) return R.raw.squillo;
        if (nome.equals("tromba")) return R.raw.tromba;
        return R.raw.sirena;
    }

    /** Il volume della sveglia va al massimo mentre suona; quello di prima si tiene da parte e si rimette. */
    private void alzaVolume() {
        try {
            AudioManager a = (AudioManager) getSystemService(AUDIO_SERVICE);
            if (leggi("volumePrima").isEmpty()) scrivi("volumePrima", String.valueOf(a.getStreamVolume(AudioManager.STREAM_ALARM)));
            a.setStreamVolume(AudioManager.STREAM_ALARM, a.getStreamMaxVolume(AudioManager.STREAM_ALARM), 0);
        } catch (RuntimeException ignorata) { }     // «Non disturbare» puo vietarlo: si suona al volume che c'e
    }

    private void rimettiVolume() {
        String prima = leggi("volumePrima");
        if (prima.isEmpty()) return;
        try {
            ((AudioManager) getSystemService(AUDIO_SERVICE)).setStreamVolume(AudioManager.STREAM_ALARM, Integer.parseInt(prima), 0);
        } catch (RuntimeException ignorata) { }
        scrivi("volumePrima", "");
    }

    private void silenzio() {
        mani.removeCallbacks(zittisci);
        suonando = null;
        if (sirena != null) {
            try { sirena.stop(); } catch (RuntimeException ignorata) { }
            sirena.release();
            sirena = null;
        }
        Vibrator v = (Vibrator) getSystemService(Context.VIBRATOR_SERVICE);
        if (v != null) v.cancel();
        rimettiVolume();
        if (sveglio.isHeld()) sveglio.release();
    }

    /** Smette di suonare ma la notifica resta, finche l'allarme non viene disinserito. */
    private void silenzia() {
        if (suonando == null) return;
        scrivi("zittita", suonando);
        silenzio();
        avvisi().cancel(ALLARME);
        avvisi().notify(ALLARME, avvisoAllarme(false));
    }
}
