package it.raptorhub.app;

import android.app.Activity;
import android.content.Intent;
import android.graphics.Color;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.os.Handler;
import android.view.WindowManager;
import android.webkit.WebView;
import android.webkit.WebViewClient;

import org.json.JSONException;
import org.json.JSONObject;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;

/** La schermata che compare quando l'allarme suona, anche sopra il blocco schermo. */
public class AllarmeActivity extends Activity {
    private final Handler dopo = new Handler();
    private WebView pagina;
    private String mostrato;
    private final Runnable guarda = new Runnable() {
        @Override public void run() {
            if (AvvisiService.suonando == null) { finish(); return; }
            if (!AvvisiService.suonando.equals(mostrato)) disegna();
            dopo.postDelayed(this, 400);
        }
    };

    @Override protected void onCreate(Bundle stato) {
        super.onCreate(stato);
        getWindow().addFlags(WindowManager.LayoutParams.FLAG_SHOW_WHEN_LOCKED
                | WindowManager.LayoutParams.FLAG_TURN_SCREEN_ON | WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
        if (Build.VERSION.SDK_INT >= 27) {
            try {
                Activity.class.getMethod("setShowWhenLocked", boolean.class).invoke(this, true);
                Activity.class.getMethod("setTurnScreenOn", boolean.class).invoke(this, true);
            } catch (Exception ignorata) { }
        }
        pagina = new WebView(this);
        pagina.setBackgroundColor(Color.rgb(40, 8, 14));
        pagina.getSettings().setJavaScriptEnabled(true);
        pagina.getSettings().setTextZoom(100);
        pagina.setWebViewClient(new WebViewClient() {
            @Override public boolean shouldOverrideUrlLoading(WebView v, String url) {
                if (url.startsWith("raptorapp://")) comando(Uri.parse(url).getHost());
                return true;
            }
        });
        setContentView(pagina);
    }

    private void disegna() {
        try {
            JSONObject dati = new JSONObject();
            dati.put("titolo", AvvisiService.titolo);
            dati.put("testo", AvvisiService.testo);
            InputStream f = getAssets().open("allarme.html");
            ByteArrayOutputStream tutto = new ByteArrayOutputStream();
            byte[] pezzo = new byte[4096];
            for (int n; (n = f.read(pezzo)) > 0; ) tutto.write(pezzo, 0, n);
            f.close();
            mostrato = AvvisiService.suonando;
            pagina.loadDataWithBaseURL("file:///android_asset/",
                    tutto.toString("UTF-8").replace("__DATI__", dati.toString().replace("<", "\\u003c")), "text/html", "utf-8", null);
        } catch (IOException e) { finish(); }
        catch (JSONException e) { finish(); }
    }

    private void comando(String cosa) {
        startService(new Intent(this, AvvisiService.class).setAction(AvvisiService.SILENZIA));
        if ("apri".equals(cosa)) {
            getWindow().addFlags(WindowManager.LayoutParams.FLAG_DISMISS_KEYGUARD);
            startActivity(new Intent(this, MainActivity.class).putExtra("vai", "allarme")
                    .addFlags(Intent.FLAG_ACTIVITY_NEW_TASK | Intent.FLAG_ACTIVITY_SINGLE_TOP));
        }
        finish();
    }

    @Override protected void onResume() {
        super.onResume();
        mostrato = null;
        dopo.removeCallbacks(guarda);
        dopo.post(guarda);
    }

    @Override protected void onPause() {
        dopo.removeCallbacks(guarda);
        super.onPause();
    }

    @Override protected void onDestroy() {
        pagina.destroy();
        super.onDestroy();
    }
}
