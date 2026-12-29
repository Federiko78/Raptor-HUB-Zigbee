package it.raptorhub.app;

import android.app.Notification;
import android.app.NotificationManager;
import android.content.Context;
import android.content.Intent;
import android.content.SharedPreferences;
import android.media.AudioAttributes;
import android.net.Uri;
import android.os.Build;
import android.os.PowerManager;
import android.webkit.CookieManager;

import java.security.SecureRandom;

/** Le scelte sugli allarmi di questo telefono e quello che serve per farli arrivare. */
final class Avvisi {
    static final String NOTIFICHE = "android.permission.POST_NOTIFICATIONS";

    static SharedPreferences scelte(Context c) { return c.getSharedPreferences("raptor", Context.MODE_PRIVATE); }

    static boolean accesi(Context c) { return scelte(c).getBoolean("avvisi", true); }

    /** Vero se questo telefono deve stare in ascolto. */
    static boolean vuole(Context c) {
        String via = scelte(c).getString("via", "");
        return accesi(c) && !scelte(c).getString("indirizzo", "").isEmpty() && (via.equals("app") || via.equals("diretta"));
    }

    static void avvia(Context c) {
        Intent i = new Intent(c, AvvisiService.class);
        if (!vuole(c)) { c.stopService(i); return; }
        try {
            if (Build.VERSION.SDK_INT >= 26) Context.class.getMethod("startForegroundService", Intent.class).invoke(c, i);
            else c.startService(i);
        } catch (Exception ignorata) { }        // Android non lo permette ora: si riprova alla prossima apertura
    }

    /** L'accesso fatto nell'app, da presentare alla Raspberry anche quando l'app e chiusa. */
    static String biscotto(Context c) {
        String b = null;
        try { b = CookieManager.getInstance().getCookie("http://" + scelte(c).getString("indirizzo", "")); }
        catch (RuntimeException ignorata) { }
        if (b == null || b.isEmpty()) return scelte(c).getString("biscotto", "");
        scelte(c).edit().putString("biscotto", b).apply();
        return b;
    }

    static String telefono(Context c) {
        String t = scelte(c).getString("telefono", "");
        if (!t.isEmpty()) return t;
        SecureRandom caso = new SecureRandom();
        StringBuilder s = new StringBuilder();
        for (int n = 0; n < 16; n++) s.append("abcdefghjkmnpqrstuvwxyz23456789".charAt(caso.nextInt(31)));
        scelte(c).edit().putString("telefono", s.toString()).apply();
        return s.toString();
    }

    static boolean puoNotificare(Context c) {
        return Build.VERSION.SDK_INT < 33 || c.checkSelfPermission(NOTIFICHE) == android.content.pm.PackageManager.PERMISSION_GRANTED;
    }

    static boolean senzaRisparmio(Context c) {
        return ((PowerManager) c.getSystemService(Context.POWER_SERVICE)).isIgnoringBatteryOptimizations(c.getPackageName());
    }

    /* I canali delle notifiche esistono da Android 8: l'app si compila con una piattaforma piu vecchia. */
    static void canale(Context c, String sigla, String nome, int importanza, boolean muto) {
        if (Build.VERSION.SDK_INT < 26) return;
        try {
            Class<?> k = Class.forName("android.app.NotificationChannel");
            Object canale = k.getConstructor(String.class, CharSequence.class, int.class).newInstance(sigla, nome, importanza);
            if (muto) {                         // il suono lo fa l'app, con il volume della sveglia
                k.getMethod("setSound", Uri.class, AudioAttributes.class).invoke(canale, null, null);
                k.getMethod("enableVibration", boolean.class).invoke(canale, false);
            }
            NotificationManager.class.getMethod("createNotificationChannel", k)
                    .invoke(c.getSystemService(Context.NOTIFICATION_SERVICE), canale);
        } catch (Exception e) { throw new IllegalStateException(e); }
    }

    static Notification.Builder notifica(Context c, String canale) {
        Notification.Builder b = new Notification.Builder(c);
        b.setSmallIcon(R.drawable.avviso);
        b.setColor(0xffb47b00);
        if (Build.VERSION.SDK_INT >= 26) {
            try { Notification.Builder.class.getMethod("setChannelId", String.class).invoke(b, canale); }
            catch (Exception e) { throw new IllegalStateException(e); }
        }
        return b;
    }
}
