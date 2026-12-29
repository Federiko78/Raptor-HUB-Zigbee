package it.raptorhub.app;

import android.app.Activity;
import android.content.ActivityNotFoundException;
import android.content.Intent;
import android.content.SharedPreferences;
import android.graphics.Color;
import android.net.Uri;
import android.os.Bundle;
import android.os.Handler;
import android.view.View;
import android.view.WindowManager;
import android.webkit.CookieManager;
import android.webkit.DownloadListener;
import android.webkit.ValueCallback;
import android.webkit.WebChromeClient;
import android.webkit.WebSettings;
import android.webkit.WebView;
import android.webkit.WebViewClient;
import android.widget.FrameLayout;
import android.widget.Toast;

import org.json.JSONException;
import org.json.JSONObject;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;

/** La vista del monitor di Raptor Hub, a tutto schermo. La pagina sta sulla Raspberry: l'app la mostra soltanto. */
public class MainActivity extends Activity {
    private static final int SCELTA_FILE = 1;
    private static final String PANNELLO_MINIMO = "0.2.29";   // dalla quale la vista si adatta a telefono e tablet
    private boolean avvisatoVecchio;
    private SharedPreferences scelte;
    private WebView web, scheda;            // scheda: le schermate dell'app, disegnate come il pannello
    private String modo = "";               // quale scheda e aperta, "" se nessuna
    private boolean fallita;
    private ValueCallback<Uri[]> attesaFile;
    private final Handler dopo = new Handler();
    private final Runnable riprova = new Runnable() {
        @Override public void run() { apri(); }
    };

    @Override protected void onCreate(Bundle stato) {
        super.onCreate(stato);
        scelte = getSharedPreferences("raptor", MODE_PRIVATE);
        FrameLayout tutto = new FrameLayout(this);
        tutto.setBackgroundColor(Color.rgb(11, 17, 31));
        web = new WebView(this);
        web.setBackgroundColor(Color.rgb(11, 17, 31));
        prepara();
        tutto.addView(web, new FrameLayout.LayoutParams(-1, -1));
        scheda = preparaScheda();
        tutto.addView(scheda, new FrameLayout.LayoutParams(-1, -1));
        setContentView(tutto);
        if (indirizzo().isEmpty()) mostra("primo");
        else { applica(); apri(); }
    }

    private String indirizzo() { return scelte.getString("indirizzo", ""); }

    private boolean tablet() { return getResources().getConfiguration().smallestScreenWidthDp >= 600; }

    private void prepara() {
        WebSettings s = web.getSettings();
        s.setJavaScriptEnabled(true);
        s.setDomStorageEnabled(true);
        s.setMediaPlaybackRequiresUserGesture(false);
        s.setTextZoom(100);                     // la grandezza dei caratteri del telefono non deve rompere le misure
        s.setSupportZoom(false);
        s.setUseWideViewPort(true);
        s.setAllowFileAccess(false);
        CookieManager.getInstance().setAcceptCookie(true);
        web.setOverScrollMode(View.OVER_SCROLL_NEVER);
        web.setVerticalScrollBarEnabled(false);
        web.setWebViewClient(new WebViewClient() {
            @Override public boolean shouldOverrideUrlLoading(WebView v, String url) {
                if (url.startsWith("raptorapp://")) {                       // dalla pagina si possono solo aprire
                    if (url.startsWith("raptorapp://impostazioni")) mostra("impostazioni");
                    return true;
                }
                String ospite = Uri.parse(url).getHost();
                String mio = Uri.parse("http://" + indirizzo()).getHost();
                if (ospite != null && ospite.equalsIgnoreCase(mio)) return false;
                try { startActivity(new Intent(Intent.ACTION_VIEW, Uri.parse(url))); }
                catch (ActivityNotFoundException e) { avvisa("Nessuna app per aprire questo indirizzo"); }
                return true;                    // fuori dalla Raspberry si va col browser
            }
            @Override public void onPageStarted(WebView v, String url, android.graphics.Bitmap icona) { fallita = false; }
            @Override public void onReceivedError(WebView v, int codice, String testo, String url) {
                fallita = true;
                if (modo.equals("indirizzo")) return;               // si sta correggendo l'indirizzo
                if (!modo.equals("errore")) mostra("errore");
                dopo.removeCallbacks(riprova);
                dopo.postDelayed(riprova, 8000);
            }
            @Override public void onPageFinished(WebView v, String url) {
                if (!fallita && modo.equals("errore")) nascondi();
                CookieManager.getInstance().flush();
                if (!fallita && "/schermo".equals(Uri.parse(url).getPath())) controllaPannello();
            }
        });
        web.setWebChromeClient(new WebChromeClient() {
            @Override public boolean onShowFileChooser(WebView v, ValueCallback<Uri[]> risposta, FileChooserParams p) {
                if (attesaFile != null) attesaFile.onReceiveValue(null);
                attesaFile = risposta;
                Intent scelta = p.createIntent();
                if (p.getMode() == FileChooserParams.MODE_OPEN_MULTIPLE) scelta.putExtra(Intent.EXTRA_ALLOW_MULTIPLE, true);
                try { startActivityForResult(scelta, SCELTA_FILE); }
                catch (ActivityNotFoundException e) { attesaFile = null; return false; }
                return true;
            }
        });
        web.setDownloadListener(new DownloadListener() {
            @Override public void onDownloadStart(String url, String agente, String disposizione, String tipo, long lunghezza) {
                avvisa("Per scaricare i file apri il pannello dal browser");
            }
        });
    }

    /** Con un pannello vecchio le scritte si sovrappongono: meglio dirlo. */
    private void controllaPannello() {
        web.evaluateJavascript("document.documentElement.getAttribute('data-app')||''", new ValueCallback<String>() {
            @Override public void onReceiveValue(String risposta) {
                String versione = risposta == null ? "" : risposta.replace("\"", "");
                if (avvisatoVecchio || !precede(versione, PANNELLO_MINIMO)) return;
                avvisatoVecchio = true;
                mostra("vecchio");
            }
        });
    }

    /** Vero se la versione a viene prima di b; quella che manca o non si legge e la piu vecchia. */
    static boolean precede(String a, String b) {
        String[] x = a.split("[.]"), y = b.split("[.]");
        for (int n = 0; n < Math.max(x.length, y.length); n++) {
            int p = 0, q = 0;
            try { if (n < x.length) p = Integer.parseInt(x[n]); } catch (NumberFormatException e) { return true; }
            try { if (n < y.length) q = Integer.parseInt(y[n]); } catch (NumberFormatException e) { q = 0; }
            if (p != q) return p < q;
        }
        return false;
    }

    @Override protected void onActivityResult(int richiesta, int esito, Intent dati) {
        if (richiesta != SCELTA_FILE || attesaFile == null) return;
        Uri[] scelti = null;
        if (esito == RESULT_OK && dati != null) {
            if (dati.getClipData() != null) {
                scelti = new Uri[dati.getClipData().getItemCount()];
                for (int n = 0; n < scelti.length; n++) scelti[n] = dati.getClipData().getItemAt(n).getUri();
            } else if (dati.getData() != null) scelti = new Uri[]{dati.getData()};
        }
        attesaFile.onReceiveValue(scelti);
        attesaFile = null;
    }

    /** Schermo acceso e nome con cui l'app si presenta alla Raspberry. */
    private void applica() {
        if (scelte.getBoolean("acceso", tablet())) getWindow().addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
        else getWindow().clearFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
        String base = WebSettings.getDefaultUserAgent(this);
        web.getSettings().setUserAgentString(base + " RaptorApp/1.2" + (scelte.getBoolean("saver", tablet()) ? " RaptorSaver" : ""));
    }

    private void apri() {
        dopo.removeCallbacks(riprova);
        web.loadUrl("http://" + indirizzo() + "/schermo");
    }

    /** Toglie http://, percorsi e spazi; senza porta si usa la 60000. Vuoto se non e un indirizzo. */
    static String pulito(String testo) {
        String t = testo.trim().replaceFirst("(?i)^https?://", "");
        int taglio = t.indexOf('/');
        if (taglio >= 0) t = t.substring(0, taglio);
        if (!t.matches("[A-Za-z0-9.-]+(:[0-9]{1,5})?")) return "";
        return t.indexOf(':') < 0 ? t + ":60000" : t;
    }

    private WebView preparaScheda() {
        WebView s = new WebView(this);
        s.setBackgroundColor(Color.TRANSPARENT);
        s.setVisibility(View.GONE);
        s.getSettings().setJavaScriptEnabled(true);
        s.getSettings().setTextZoom(100);
        s.setOverScrollMode(View.OVER_SCROLL_NEVER);
        s.setOnLongClickListener(new View.OnLongClickListener() {
            @Override public boolean onLongClick(View v) { return false; }
        });
        s.setWebViewClient(new WebViewClient() {
            @Override public boolean shouldOverrideUrlLoading(WebView v, String url) {
                if (url.startsWith("raptorapp://")) comando(Uri.parse(url));
                return true;                    // le schede non portano altrove
            }
        });
        return s;
    }

    private void mostra(String quale) {
        try {
            JSONObject dati = new JSONObject();
            dati.put("modo", quale);
            dati.put("indirizzo", indirizzo());
            dati.put("acceso", scelte.getBoolean("acceso", tablet()));
            dati.put("saver", scelte.getBoolean("saver", tablet()));
            InputStream f = getAssets().open("app.html");
            ByteArrayOutputStream tutto = new ByteArrayOutputStream();
            byte[] pezzo = new byte[4096];
            for (int n; (n = f.read(pezzo)) > 0; ) tutto.write(pezzo, 0, n);
            f.close();
            String pagina = tutto.toString("UTF-8").replace("__DATI__", dati.toString());
            modo = quale;
            scheda.loadDataWithBaseURL("file:///android_asset/", pagina, "text/html", "utf-8", null);
            scheda.setVisibility(View.VISIBLE);
            scheda.requestFocus();
        } catch (IOException e) { avvisa("Schermata non disponibile"); }
        catch (JSONException e) { avvisa("Schermata non disponibile"); }
    }

    private void nascondi() {
        modo = "";
        scheda.setVisibility(View.GONE);
        scheda.loadUrl("about:blank");
        web.requestFocus();
        tuttoSchermo();
    }

    /** Quello che chiede una scheda dell'app. */
    private void comando(Uri c) {
        String cosa = c.getHost();
        if ("riprova".equals(cosa)) apri();
        else if ("cambia".equals(cosa)) { dopo.removeCallbacks(riprova); mostra("indirizzo"); }
        else if ("annulla".equals(cosa)) {
            boolean daErrore = modo.equals("indirizzo");
            nascondi();
            if (daErrore) { mostra("errore"); apri(); }
        } else if ("salva".equals(cosa)) {
            SharedPreferences.Editor e = scelte.edit();
            String nuovo = c.getQueryParameter("indirizzo");
            if (nuovo != null) {
                if (pulito(nuovo).isEmpty()) return;
                e.putString("indirizzo", pulito(nuovo));
            }
            if (c.getQueryParameter("acceso") != null) e.putBoolean("acceso", "1".equals(c.getQueryParameter("acceso")));
            if (c.getQueryParameter("saver") != null) e.putBoolean("saver", "1".equals(c.getQueryParameter("saver")));
            e.apply();
            nascondi();
            applica();
            apri();
        }
    }

    private void avvisa(String testo) { Toast.makeText(this, testo, Toast.LENGTH_LONG).show(); }

    private void tuttoSchermo() {
        getWindow().getDecorView().setSystemUiVisibility(View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY
                | View.SYSTEM_UI_FLAG_FULLSCREEN | View.SYSTEM_UI_FLAG_HIDE_NAVIGATION
                | View.SYSTEM_UI_FLAG_LAYOUT_STABLE | View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN
                | View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION);
    }

    @Override public void onWindowFocusChanged(boolean fuoco) {
        super.onWindowFocusChanged(fuoco);
        if (fuoco) tuttoSchermo();
    }

    @Override public void onBackPressed() {
        if (modo.equals("impostazioni") || modo.equals("vecchio")) { nascondi(); return; }
        if (modo.equals("indirizzo")) { comando(Uri.parse("raptorapp://annulla")); return; }
        String url = web.getUrl();
        String percorso = url == null ? null : Uri.parse(url).getPath();
        if (!modo.isEmpty() || percorso == null
                || percorso.equals("/schermo") || percorso.equals("/accesso")) super.onBackPressed();
        else apri();                            // dal pannello completo si torna alla vista del monitor
    }

    @Override protected void onResume() {
        super.onResume();
        web.onResume();
        tuttoSchermo();
        if (modo.equals("errore") && !indirizzo().isEmpty()) apri();
    }

    @Override protected void onPause() {
        dopo.removeCallbacks(riprova);
        CookieManager.getInstance().flush();
        web.onPause();
        super.onPause();
    }

    @Override protected void onDestroy() {
        web.destroy();
        scheda.destroy();
        super.onDestroy();
    }
}
