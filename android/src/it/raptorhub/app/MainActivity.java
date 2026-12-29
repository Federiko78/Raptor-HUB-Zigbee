package it.raptorhub.app;

import android.app.Activity;
import android.app.AlertDialog;
import android.content.ActivityNotFoundException;
import android.content.DialogInterface;
import android.content.Intent;
import android.content.SharedPreferences;
import android.graphics.Color;
import android.net.Uri;
import android.os.Bundle;
import android.os.Handler;
import android.text.InputType;
import android.view.Gravity;
import android.view.View;
import android.view.WindowManager;
import android.webkit.CookieManager;
import android.webkit.DownloadListener;
import android.webkit.ValueCallback;
import android.webkit.WebChromeClient;
import android.webkit.WebSettings;
import android.webkit.WebView;
import android.webkit.WebViewClient;
import android.widget.Button;
import android.widget.CheckBox;
import android.widget.EditText;
import android.widget.FrameLayout;
import android.widget.LinearLayout;
import android.widget.ScrollView;
import android.widget.TextView;
import android.widget.Toast;

/** La vista del monitor di Raptor Hub, a tutto schermo. La pagina sta sulla Raspberry: l'app la mostra soltanto. */
public class MainActivity extends Activity {
    private static final int SCELTA_FILE = 1;
    private static final String PANNELLO_MINIMO = "0.2.29";   // dalla quale la vista si adatta a telefono e tablet
    private boolean avvisatoVecchio;
    private SharedPreferences scelte;
    private WebView web;
    private LinearLayout errore;
    private boolean fallita;
    private ValueCallback<Uri[]> attesaFile;
    private AlertDialog finestra;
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
        errore = paginaErrore();
        errore.setVisibility(View.GONE);
        tutto.addView(errore, new FrameLayout.LayoutParams(-1, -1));
        setContentView(tutto);
        if (indirizzo().isEmpty()) impostazioni();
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
                if (url.startsWith("raptorapp://")) { impostazioni(); return true; }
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
                errore.setVisibility(View.VISIBLE);
                dopo.removeCallbacks(riprova);
                dopo.postDelayed(riprova, 8000);
            }
            @Override public void onPageFinished(WebView v, String url) {
                if (!fallita) errore.setVisibility(View.GONE);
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
                new AlertDialog.Builder(MainActivity.this, android.R.style.Theme_Material_Dialog_Alert)
                        .setTitle("Aggiorna il pannello")
                        .setMessage("La Raspberry ha una versione vecchia di Raptor Hub e la vista non si adatta a questo schermo.\n\n"
                                + "Rotellina → pannello completo → Manutenzione → Cerca aggiornamento → Installa e riavvia.")
                        .setPositiveButton("Ho capito", null).show();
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
        web.getSettings().setUserAgentString(base + " RaptorApp/1.1" + (scelte.getBoolean("saver", tablet()) ? " RaptorSaver" : ""));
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

    private int punti(int n) { return Math.round(n * getResources().getDisplayMetrics().density); }

    private void impostazioni() {
        if (finestra != null && finestra.isShowing()) return;
        LinearLayout dentro = new LinearLayout(this);
        dentro.setOrientation(LinearLayout.VERTICAL);
        dentro.setPadding(punti(24), punti(8), punti(24), punti(8));
        TextView spiega = new TextView(this);
        spiega.setText("Indirizzo della Raspberry sulla rete di casa");
        dentro.addView(spiega);
        final EditText campo = new EditText(this);
        campo.setHint("per esempio 192.168.1.50");
        campo.setInputType(InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_VARIATION_URI);
        campo.setSingleLine(true);
        campo.setText(indirizzo().replaceFirst(":60000$", ""));
        dentro.addView(campo);
        final CheckBox acceso = new CheckBox(this);
        acceso.setText("Tieni lo schermo acceso");
        acceso.setChecked(scelte.getBoolean("acceso", tablet()));
        dentro.addView(acceso);
        final CheckBox saver = new CheckBox(this);
        saver.setText("Screensaver come sul monitor");
        saver.setChecked(scelte.getBoolean("saver", tablet()));
        dentro.addView(saver);
        ScrollView scorre = new ScrollView(this);
        scorre.addView(dentro);
        AlertDialog.Builder b = new AlertDialog.Builder(this, android.R.style.Theme_Material_Dialog_Alert)
                .setTitle("Raptor Hub").setView(scorre).setPositiveButton("Collega", null);
        if (!indirizzo().isEmpty()) b.setNegativeButton("Annulla", null);
        finestra = b.create();
        finestra.setCancelable(!indirizzo().isEmpty());
        finestra.setOnDismissListener(new DialogInterface.OnDismissListener() {
            @Override public void onDismiss(DialogInterface d) { tuttoSchermo(); }
        });
        finestra.show();
        finestra.getButton(AlertDialog.BUTTON_POSITIVE).setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                String nuovo = pulito(campo.getText().toString());
                if (nuovo.isEmpty()) { campo.setError("Scrivi un indirizzo, per esempio 192.168.1.50"); return; }
                scelte.edit().putString("indirizzo", nuovo).putBoolean("acceso", acceso.isChecked())
                        .putBoolean("saver", saver.isChecked()).apply();
                finestra.dismiss();
                applica();
                errore.setVisibility(View.GONE);
                apri();
            }
        });
    }

    private LinearLayout paginaErrore() {
        LinearLayout l = new LinearLayout(this);
        l.setOrientation(LinearLayout.VERTICAL);
        l.setGravity(Gravity.CENTER);
        l.setPadding(punti(32), punti(32), punti(32), punti(32));
        l.setBackgroundColor(Color.rgb(11, 17, 31));
        l.setClickable(true);
        TextView testo = new TextView(this);
        testo.setText("La Raspberry non risponde.\n\nControlla di essere sul Wi-Fi di casa. Riprovo da solo tra pochi secondi.");
        testo.setTextColor(Color.rgb(238, 243, 253));
        testo.setTextSize(18);
        testo.setGravity(Gravity.CENTER);
        l.addView(testo);
        Button ancora = new Button(this);
        ancora.setText("Riprova");
        ancora.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { apri(); }
        });
        l.addView(ancora, new LinearLayout.LayoutParams(punti(240), -2));
        Button cambia = new Button(this);
        cambia.setText("Cambia indirizzo");
        cambia.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { dopo.removeCallbacks(riprova); impostazioni(); }
        });
        l.addView(cambia, new LinearLayout.LayoutParams(punti(240), -2));
        return l;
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
        String url = web.getUrl();
        String percorso = url == null ? null : Uri.parse(url).getPath();
        if (errore.getVisibility() == View.VISIBLE || percorso == null
                || percorso.equals("/schermo") || percorso.equals("/accesso")) super.onBackPressed();
        else apri();                            // dal pannello completo si torna alla vista del monitor
    }

    @Override protected void onResume() {
        super.onResume();
        web.onResume();
        tuttoSchermo();
        if (errore.getVisibility() == View.VISIBLE && !indirizzo().isEmpty()) apri();
    }

    @Override protected void onPause() {
        dopo.removeCallbacks(riprova);
        CookieManager.getInstance().flush();
        web.onPause();
        super.onPause();
    }

    @Override protected void onDestroy() {
        web.destroy();
        super.onDestroy();
    }
}
