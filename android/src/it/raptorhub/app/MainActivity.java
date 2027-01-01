package it.raptorhub.app;

import android.app.Activity;
import android.app.PendingIntent;
import android.content.Context;
import android.content.ActivityNotFoundException;
import android.content.Intent;
import android.content.SharedPreferences;
import android.content.pm.PackageInstaller;
import android.content.pm.PackageManager;
import android.content.res.ColorStateList;
import android.graphics.Color;
import android.net.ConnectivityManager;
import android.net.Network;
import android.net.NetworkCapabilities;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.os.Handler;
import android.os.SystemClock;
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
import android.widget.FrameLayout;
import android.widget.LinearLayout;
import android.widget.ProgressBar;
import android.widget.TextView;
import android.widget.Toast;

import org.json.JSONException;
import org.json.JSONObject;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileInputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.net.InetSocketAddress;
import java.net.Socket;

/** La vista del monitor di Raptor Hub, a tutto schermo. La pagina sta sulla Raspberry: l'app la mostra soltanto. */
public class MainActivity extends Activity {
    private static final int SCELTA_FILE = 1, CHIEDI_NOTIFICHE = 2;
    static volatile boolean visibile;        // con l'app davanti, l'allarme si mostra subito a tutto schermo
    private boolean chiestiPermessi;
    private String vaiA;                     // scheda da aprire appena la vista e pronta
    private static final String PANNELLO_MINIMO = "0.2.29";   // dalla quale la vista si adatta a telefono e tablet
    private boolean avvisatoVecchio;
    private SharedPreferences scelte;
    private WebView web, scheda;            // scheda: le schermate dell'app, disegnate come il pannello
    private String modo = "";               // quale scheda e aperta, "" se nessuna
    private boolean fallita;
    private ValueCallback<Uri[]> attesaFile;
    private final Handler dopo = new Handler();
    private final Runnable riprova = new Runnable() {
        @Override public void run() { controlla(true); }
    };
    private static final String TAILSCALE = "com.tailscale.ipn";
    private static MainActivity aperta;      // per dire alla schermata com'e andata l'installazione
    private String statoAgg = "{\"fase\":\"cerco\"}";   // quello che la scheda Aggiorna sta mostrando
    private JSONObject nuova;                // la versione trovata su GitHub
    private volatile boolean scarico;
    private boolean attesaPermesso;
    private Intent daConfermare;            // la conferma di Android arrivata con l'app in secondo piano
    // la pagina e pronta quando ha le schede in basso, il suo tema e niente davanti
    static final String PRONTA = "!!(document.querySelector('#barra-tocco button')&&document.documentElement.dataset.tema"
            + "&&!document.querySelector('body>.attesa')&&(!document.fonts||document.fonts.status==='loaded'))";
    private FrameLayout avvio;              // la schermata di presentazione, sopra la pagina finche non e pronta
    private TextView avvioStato;
    private long avvioDa;
    private boolean caricata;               // la pagina di Raptor Hub e gia sullo schermo
    private boolean appenaAperta;           // aperta da chiusa: si puo partire dallo screensaver
    private boolean controllando;
    private volatile int giro;              // un controllo nuovo annulla quello vecchio
    private int errori;
    private boolean vpnMostrata;            // quello che dice l'avviso sullo schermo
    private final Runnable togli = new Runnable() {
        @Override public void run() {
            avvio.animate().alpha(0).setDuration(350).withEndAction(new Runnable() {
                @Override public void run() { if (caricata) avvio.setVisibility(View.GONE); }
            });
        }
    };

    @Override protected void onCreate(Bundle stato) {
        super.onCreate(stato);
        aperta = this;
        scelte = getSharedPreferences("raptor", MODE_PRIVATE);
        FrameLayout tutto = new FrameLayout(this);
        tutto.setBackgroundColor(Color.rgb(11, 17, 31));
        web = new WebView(this);
        web.setBackgroundColor(Color.rgb(11, 17, 31));
        prepara();
        tutto.addView(web, new FrameLayout.LayoutParams(-1, -1));
        avvio = preparaAvvio();
        tutto.addView(avvio, new FrameLayout.LayoutParams(-1, -1));
        scheda = preparaScheda();
        tutto.addView(scheda, new FrameLayout.LayoutParams(-1, -1));
        setContentView(tutto);
        vaiA = getIntent().getStringExtra("vai");
        appenaAperta = stato == null && vaiA == null;     // non quando si arriva da un avviso
        if (indirizzo().isEmpty()) { avvio.setVisibility(View.GONE); mostra("primo"); }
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
                    if (url.startsWith("raptorapp://aggiorna")) apriAggiorna();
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
                caricata = false;
                if (modo.equals("indirizzo")) return;               // si sta correggendo l'indirizzo
                mostraAvvio("Mi collego a Raptor Hub\u2026");
                dopo.removeCallbacks(riprova);
                if (errori++ == 0) dopo.postDelayed(riprova, 1500); // mentre la VPN si accende la rete cambia: si riprova subito
                else nonRaggiungibile();
            }
            @Override public void onPageFinished(WebView v, String url) {
                if (!fallita && modo.equals("errore")) nascondi();
                CookieManager.getInstance().flush();
                if (!fallita && url.startsWith("http")) {
                    errori = 0;
                    caricata = true;
                    if ("/schermo".equals(Uri.parse(url).getPath())) aspettaPronta(0);
                    else togliAvvio();
                }
                if (!fallita && "/schermo".equals(Uri.parse(url).getPath())) {
                    controllaPannello();
                    apriScheda();
                    preparaAllarmi();
                }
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

    /** La copertina con l'occhio del rapace e il nome, e sotto quello che l'app sta facendo. */
    private FrameLayout preparaAvvio() {
        float p = getResources().getDisplayMetrics().density;
        FrameLayout f = new FrameLayout(this);
        f.setBackgroundColor(Color.rgb(4, 20, 26));
        f.setClickable(true);                   // i tocchi non arrivano alla pagina che si sta caricando
        final Copertina copertina = new Copertina(this, tablet());
        f.addView(copertina, new FrameLayout.LayoutParams(-1, -1));
        final LinearLayout riga = new LinearLayout(this);
        riga.setOrientation(LinearLayout.HORIZONTAL);
        riga.setGravity(Gravity.CENTER);
        ProgressBar ruota = new ProgressBar(this, null, android.R.attr.progressBarStyleSmall);
        ruota.setIndeterminateTintList(ColorStateList.valueOf(Color.rgb(227, 182, 90)));
        final LinearLayout.LayoutParams posto = new LinearLayout.LayoutParams((int) (18 * p), (int) (18 * p));
        posto.rightMargin = (int) (10 * p);
        riga.addView(ruota, posto);
        avvioStato = new TextView(this);
        avvioStato.setTextSize(15);
        avvioStato.setTextColor(Color.rgb(159, 191, 196));
        riga.addView(avvioStato, new LinearLayout.LayoutParams(-2, -2));
        FrameLayout.LayoutParams in = new FrameLayout.LayoutParams(-1, -2, Gravity.BOTTOM);
        in.bottomMargin = (int) (34 * p);
        f.addView(riga, in);
        // in piedi la riga sta in fondo; coricato va sotto la frase, a sinistra
        f.addOnLayoutChangeListener(new View.OnLayoutChangeListener() {
            @Override public void onLayoutChange(View v, int l, int t, int r, int b, int l0, int t0, int r0, int b0) {
                final int w = r - l, h = b - t;
                if (w <= 0 || h <= 0 || (w == r0 - l0 && h == b0 - t0)) return;
                v.post(new Runnable() {
                    @Override public void run() {
                        float p = getResources().getDisplayMetrics().density;
                        float[] dove = copertina.postoStato(w, h);
                        avvioStato.setTextSize(android.util.TypedValue.COMPLEX_UNIT_PX, dove[4]);
                        FrameLayout.LayoutParams in;
                        if (dove[0] == 0) {
                            in = new FrameLayout.LayoutParams(-1, -2, Gravity.BOTTOM);
                            in.bottomMargin = (int) (34 * p);
                            riga.setGravity(Gravity.CENTER);
                        } else {
                            in = new FrameLayout.LayoutParams((int) dove[3], -2, Gravity.TOP | Gravity.LEFT);
                            in.leftMargin = (int) dove[1];
                            in.topMargin = (int) dove[2];
                            riga.setGravity(Gravity.CENTER_VERTICAL | Gravity.LEFT);
                        }
                        riga.setLayoutParams(in);
                        copertina.invalidate();
                    }
                });
            }
        });
        return f;
    }

    private void mostraAvvio(String testo) {
        avvioStato.setText(testo);
        if (avvio.getVisibility() == View.VISIBLE && avvio.getAlpha() == 1) return;
        dopo.removeCallbacks(togli);
        avvio.animate().cancel();
        avvio.setAlpha(1);
        avvio.setVisibility(View.VISIBLE);
        avvioDa = SystemClock.elapsedRealtime();
    }

    /** Resta almeno un attimo, per non diventare un altro lampo; dalla notifica dell'allarme se ne va subito. */
    private void togliAvvio() {
        dopo.removeCallbacks(togli);
        if (avvio.getVisibility() != View.VISIBLE) return;
        long manca = "allarme".equals(vaiA) ? 0 : 1200 - (SystemClock.elapsedRealtime() - avvioDa);
        dopo.postDelayed(togli, Math.max(0, manca));
    }

    private void aspettaPronta(final int volta) {
        web.evaluateJavascript(PRONTA, new ValueCallback<String>() {
            @Override public void onReceiveValue(String risposta) {
                if (!caricata) return;
                if ("true".equals(risposta) || volta >= 50)     // con un pannello vecchio non si aspetta per sempre
                    dopo.postDelayed(new Runnable() {
                        @Override public void run() { if (caricata) togliAvvio(); }
                    }, 400);
                else dopo.postDelayed(new Runnable() {
                    @Override public void run() { aspettaPronta(volta + 1); }
                }, 150);
            }
        });
    }

    private boolean vpnAccesa() {
        ConnectivityManager c = (ConnectivityManager) getSystemService(CONNECTIVITY_SERVICE);
        for (Network n : c.getAllNetworks()) {
            NetworkCapabilities q = c.getNetworkCapabilities(n);
            if (q != null && q.hasTransport(NetworkCapabilities.TRANSPORT_VPN)) return true;
        }
        return false;
    }

    private boolean haTailscale() {
        try { getPackageManager().getPackageInfo(TAILSCALE, 0); return true; }
        catch (PackageManager.NameNotFoundException e) { return false; }
    }

    /** Il comando con cui Tailscale accetta di collegarsi su richiesta di un'altra app. */
    private void accendiTailscale() {
        Intent i = new Intent(TAILSCALE + ".CONNECT_VPN");
        i.setClassName(TAILSCALE, TAILSCALE + ".IPNReceiver");
        i.addFlags(Intent.FLAG_INCLUDE_STOPPED_PACKAGES);
        sendBroadcast(i);
    }

    private void apriTailscale() {
        Intent i = getPackageManager().getLaunchIntentForPackage(TAILSCALE);
        if (i != null) startActivity(i);
        else avvisa("Tailscale non \u00e8 installato");
    }

    static boolean risponde(String dove) {
        int due = dove.lastIndexOf(':');
        Socket s = new Socket();
        try {
            s.connect(new InetSocketAddress(dove.substring(0, due), Integer.parseInt(dove.substring(due + 1))), 2000);
            return true;
        } catch (IOException e) { return false; }
        catch (RuntimeException e) { return false; }
        finally {
            try { s.close(); } catch (IOException ignorata) { }
        }
    }

    /** VPN spenta: si accende. Poi si vede se Raptor Hub risponde; quieto = senza toccare quello che si vede. */
    private void controlla(boolean quieto) {
        dopo.removeCallbacks(riprova);
        final int mio = ++giro;
        final String dove = indirizzo();
        if (dove.isEmpty()) return;
        controllando = true;
        if (!quieto) {
            if (modo.equals("errore")) nascondi();
            mostraAvvio("Mi collego a Raptor Hub\u2026");
        }
        new Thread() {
            @Override public void run() {
                long inizio = SystemClock.elapsedRealtime();
                boolean chiesta = false;
                if (!vpnAccesa() && haTailscale()) {
                    accendiTailscale();
                    chiesta = true;
                    dopo.post(new Runnable() {
                        @Override public void run() { if (mio == giro) avvioStato.setText("Accendo la VPN\u2026"); }
                    });
                }
                boolean trovato = false;
                for (int volta = 1; mio == giro; volta++) {
                    long passati = SystemClock.elapsedRealtime() - inizio;
                    // appena chiesta la VPN le si lascia il tempo di salire, altrimenti il cambio di rete taglia il caricamento
                    if ((!chiesta || vpnAccesa() || passati > 5000) && risponde(dove)) { trovato = true; break; }
                    if (passati > (chiesta ? 15000 : 6000)) break;
                    SystemClock.sleep(600);
                    if (chiesta && volta % 6 == 0 && !vpnAccesa()) accendiTailscale();
                }
                final boolean bene = trovato;
                dopo.post(new Runnable() {
                    @Override public void run() {
                        if (mio != giro || isFinishing() || isDestroyed()) return;
                        controllando = false;
                        if (!bene) { nonRaggiungibile(); return; }
                        if (modo.equals("errore")) nascondi();
                        if (caricata) togliAvvio();
                        else carica();
                    }
                });
            }
        }.start();
    }

    private void nonRaggiungibile() {
        controllando = false;
        if (modo.equals("indirizzo") || modo.equals("primo")) return;
        if (!modo.equals("errore") || vpnMostrata != vpnAccesa()) { vpnMostrata = vpnAccesa(); mostra("errore"); }
        dopo.removeCallbacks(riprova);
        dopo.postDelayed(riprova, 8000);
    }

    /** Dalla notifica dell'allarme si arriva direttamente alla scheda per disinserire. */
    private void apriScheda() {
        if (!"allarme".equals(vaiA)) return;
        vaiA = null;
        web.evaluateJavascript("(function prova(n){var t=[].slice.call(document.querySelectorAll('#barra-tocco button'))"
                + ".filter(function(b){return /allarme/i.test(b.textContent)})[0];"
                + "if(t)t.click();else if(n<20)setTimeout(function(){prova(n+1)},250)})(0)", null);
    }

    @Override protected void onNewIntent(Intent i) {
        super.onNewIntent(i);
        String dove = i.getStringExtra("vai");
        if (dove == null || indirizzo().isEmpty()) return;
        vaiA = dove;
        String url = web.getUrl();
        if (modo.isEmpty() && url != null && "/schermo".equals(Uri.parse(url).getPath())) apriScheda();
        else { nascondi(); apri(); }
    }

    /** Chiede alla Raspberry come arriva l'allarme e, se tocca all'app, si mette in ascolto. */
    private void preparaAllarmi() {
        final android.content.Context qui = getApplicationContext();
        final String prima = scelta(qui);
        new Thread() {
            @Override public void run() {
                try {
                    new Ascolto(lettore(qui)).chiediRaspberry(0);
                } catch (IOException ignorata) {            // pannello vecchio o Raspberry lontana: vale la scelta di prima
                } catch (JSONException ignorata) { }
                dopo.post(new Runnable() {
                    @Override public void run() {
                        if (isFinishing() || isDestroyed()) return;
                        Avvisi.avvia(qui);
                        if (Avvisi.vuole(qui) && !prima.equals(scelta(qui)))      // scelta nuova: si cambia subito strada
                            qui.startService(new Intent(qui, AvvisiService.class).setAction(AvvisiService.RINFRESCA));
                        if (Avvisi.vuole(qui) && !chiestiPermessi && modo.isEmpty()
                                && (!Avvisi.puoNotificare(qui) || !Avvisi.senzaRisparmio(qui))) {
                            chiestiPermessi = true;
                            mostra("permessi");
                        }
                    }
                });
            }
        }.start();
    }

    private static String scelta(android.content.Context c) {
        return Avvisi.scelte(c).getString("via", "") + " " + Avvisi.scelte(c).getString("canale", "");
    }

    /** Per leggere la scelta del pannello senza far suonare niente: a quello pensa il servizio. */
    private static Ascolto.Ospite lettore(final android.content.Context c) {
        return new Ascolto.Ospite() {
            @Override public String indirizzo() { return leggi("indirizzo"); }
            @Override public String biscotto() { return Avvisi.biscotto(c); }
            @Override public String telefono() { return Avvisi.telefono(c); }
            @Override public String leggi(String k) { return Avvisi.scelte(c).getString(k, ""); }
            @Override public void scrivi(String k, String v) {
                if (k.equals("via") || k.equals("server") || k.equals("canale") || k.equals("pannello") || k.equals("ultimo") || k.equals("dal")
                        || k.equals("come") || k.equals("suono") || k.equals("forte"))
                    Avvisi.scelte(c).edit().putString(k, v).commit();
            }
            @Override public void suona(String sigla, String titolo, String testo) { }
            @Override public void ferma(String sigla) { }
            @Override public void stato(int stato) { }
        };
    }

    private void chiediRisparmio() {
        if (Avvisi.senzaRisparmio(this)) return;
        try {
            startActivity(new Intent(android.provider.Settings.ACTION_REQUEST_IGNORE_BATTERY_OPTIMIZATIONS,
                    Uri.parse("package:" + getPackageName())));
        } catch (ActivityNotFoundException e) { avvisa("Togli il risparmio batteria per Raptor Hub dalle impostazioni di Android"); }
    }

    @Override public void onRequestPermissionsResult(int richiesta, String[] quali, int[] esiti) {
        if (richiesta != CHIEDI_NOTIFICHE) return;
        if (!Avvisi.puoNotificare(this)) avvisa("Senza notifiche l'allarme non compare: attivale dalle impostazioni di Android");
        chiediRisparmio();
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
        web.getSettings().setUserAgentString(base + " RaptorApp/1.10" + (scelte.getBoolean("saver", tablet()) ? " RaptorSaver" : ""));
    }

    /** La prima volta passa dal controllo della connessione, poi carica e basta. */
    private void apri() {
        if (caricata) carica();
        else controlla(false);
    }

    private void carica() {
        dopo.removeCallbacks(riprova);
        boolean subito = appenaAperta && scelte.getBoolean("subito", false) && scelte.getBoolean("saver", tablet());
        web.loadUrl("http://" + indirizzo() + "/schermo" + (subito ? "?subito=1" : ""));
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
            @Override public void onPageFinished(WebView v, String url) { if (modo.equals("aggiorna")) spingiAgg(); }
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
            dati.put("subito", scelte.getBoolean("subito", false));
            dati.put("avvisi", Avvisi.accesi(this));
            dati.put("situazione", Avvisi.vuole(this) ? AvvisiService.situazione : "");
            dati.put("vpn", vpnAccesa());
            dati.put("tailscale", haTailscale());
            dati.put("versione", versioneMia());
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
        if ("riprova".equals(cosa)) { errori = 0; controlla(false); }
        else if ("tailscale".equals(cosa)) apriTailscale();
        else if ("aggiorna".equals(cosa)) apriAggiorna();
        else if ("scarica".equals(cosa)) scaricaEInstalla();
        else if ("consenti".equals(cosa)) chiediInstallare();
        else if ("permessi".equals(cosa)) {
            nascondi();
            if (!Avvisi.puoNotificare(this)) requestPermissions(new String[]{Avvisi.NOTIFICHE}, CHIEDI_NOTIFICHE);
            else chiediRisparmio();
        }
        else if ("cambia".equals(cosa)) { dopo.removeCallbacks(riprova); mostra("indirizzo"); }
        else if ("annulla".equals(cosa)) {
            boolean daIndirizzo = modo.equals("indirizzo");
            nascondi();
            if (daIndirizzo) controlla(false);
        } else if ("salva".equals(cosa)) {
            SharedPreferences.Editor e = scelte.edit();
            String nuovo = c.getQueryParameter("indirizzo");
            if (nuovo != null) {
                if (pulito(nuovo).isEmpty()) return;
                e.putString("indirizzo", pulito(nuovo));
            }
            if (c.getQueryParameter("acceso") != null) e.putBoolean("acceso", "1".equals(c.getQueryParameter("acceso")));
            if (c.getQueryParameter("saver") != null) e.putBoolean("saver", "1".equals(c.getQueryParameter("saver")));
            if (c.getQueryParameter("subito") != null) e.putBoolean("subito", "1".equals(c.getQueryParameter("subito")));
            if (c.getQueryParameter("avvisi") != null) e.putBoolean("avvisi", "1".equals(c.getQueryParameter("avvisi")));
            if (nuovo != null && !pulito(nuovo).equals(indirizzo())) e.remove("via").remove("canale").remove("biscotto").remove("ultimo").remove("dal").remove("come").remove("suono").remove("forte");
            e.apply();
            if (nuovo != null) { caricata = false; errori = 0; }
            chiestiPermessi = false;
            Avvisi.avvia(this);
            nascondi();
            applica();
            apri();
        }
    }

    // ------------------------------------------------------------ l'aggiornamento dell'app, preso da GitHub

    private String versioneMia() {
        try { return getPackageManager().getPackageInfo(getPackageName(), 0).versionName; }
        catch (PackageManager.NameNotFoundException e) { return ""; }
    }

    private int codiceMio() {
        try { return getPackageManager().getPackageInfo(getPackageName(), 0).versionCode; }
        catch (PackageManager.NameNotFoundException e) { return 0; }
    }

    /** Dice alla scheda a che punto siamo. */
    private void agg(final String fase, final Object... coppie) {
        JSONObject o = new JSONObject();
        try {
            o.put("fase", fase);
            for (int i = 0; i + 1 < coppie.length; i += 2) o.put((String) coppie[i], coppie[i + 1]);
        } catch (JSONException e) { return; }
        final String testo = o.toString();
        dopo.post(new Runnable() {
            @Override public void run() { statoAgg = testo; spingiAgg(); }
        });
    }

    private void spingiAgg() {
        if (modo.equals("aggiorna")) scheda.evaluateJavascript("window.aggStato&&aggStato(" + statoAgg + ")", null);
    }

    private void apriAggiorna() {
        if (!scarico) statoAgg = "{\"fase\":\"cerco\"}";
        mostra("aggiorna");
        if (scarico) return;
        new Thread() {
            @Override public void run() {
                try {
                    JSONObject o = new JSONObject(Scarico.foglietto());
                    if (o.getInt("codice") <= codiceMio()) agg("ultima", "versione", versioneMia());
                    else {
                        nuova = o;
                        agg("nuova", "versione", o.getString("versione"), "mia", versioneMia(), "novita", o.optJSONArray("novita"));
                    }
                } catch (IOException e) { agg("errore", "testo", "Non riesco a leggere GitHub: controlla la connessione a internet e riprova."); }
                catch (JSONException e) { agg("errore", "testo", "La risposta di GitHub non si legge: riprova tra qualche minuto."); }
            }
        }.start();
    }

    private boolean puoInstallare() {
        if (Build.VERSION.SDK_INT < 26) return true;
        try { return (Boolean) PackageManager.class.getMethod("canRequestPackageInstalls").invoke(getPackageManager()); }
        catch (Exception e) { return true; }        // nel dubbio lo chiede Android al momento di installare
    }

    private void chiediInstallare() {
        attesaPermesso = true;
        try { startActivity(new Intent("android.settings.MANAGE_UNKNOWN_APP_SOURCES", Uri.parse("package:" + getPackageName()))); }
        catch (ActivityNotFoundException e) { avvisa("Consenti l'installazione dalle impostazioni di Android"); }
    }

    private void scaricaEInstalla() {
        if (scarico || nuova == null) return;
        if (!puoInstallare()) { agg("permesso"); return; }
        scarico = true;
        agg("scarico", "parte", 0);
        final JSONObject quale = nuova;
        new Thread() {
            @Override public void run() {
                File file = new File(getCacheDir(), "aggiornamento.apk");
                try {
                    Scarico.app(file, quale.optString("sha256"), quale.optLong("dimensione"), new Scarico.Avanti() {
                        @Override public void parte(int percento) { agg("scarico", "parte", percento); }
                    });
                    agg("installo");
                    consegna(file);
                } catch (IOException e) { agg("errore", "testo", "Scaricamento non riuscito: " + e.getMessage()); }
                catch (RuntimeException e) { agg("errore", "testo", "Android non ha accettato il file."); }
                finally { scarico = false; file.delete(); }
            }
        }.start();
    }

    /** Passa il file ad Android, che chiede conferma e installa. */
    private void consegna(File file) throws IOException {
        PackageInstaller installa = getPackageManager().getPackageInstaller();
        PackageInstaller.SessionParams come = new PackageInstaller.SessionParams(PackageInstaller.SessionParams.MODE_FULL_INSTALL);
        come.setAppPackageName(getPackageName());
        int numero = installa.createSession(come);
        PackageInstaller.Session s = installa.openSession(numero);
        try {
            InputStream in = new FileInputStream(file);
            OutputStream out = s.openWrite("RaptorHub.apk", 0, file.length());
            try {
                byte[] pezzo = new byte[16384];
                for (int n; (n = in.read(pezzo)) > 0; ) out.write(pezzo, 0, n);
                s.fsync(out);
            } finally { out.close(); in.close(); }
            int modi = PendingIntent.FLAG_UPDATE_CURRENT | (Build.VERSION.SDK_INT >= 31 ? 0x02000000 : 0);   // FLAG_MUTABLE
            s.commit(PendingIntent.getBroadcast(this, numero, new Intent(this, Installato.class), modi).getIntentSender());
        } finally { s.close(); }
    }

    /** Android fa aprire finestre solo all'app che si vede: altrimenti si aspetta che torni davanti. */
    static void chiediConferma(Context c, Intent conferma) {
        conferma.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK);
        if (aperta != null && !aperta.visibile) aperta.daConfermare = conferma;
        else c.startActivity(conferma);
    }

    static void installazioneFallita(String perche) {
        if (aperta != null) aperta.agg("errore", "testo", perche);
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
        if (modo.equals("impostazioni") || modo.equals("vecchio") || modo.equals("permessi") || modo.equals("aggiorna")) { nascondi(); return; }
        if (modo.equals("indirizzo")) { comando(Uri.parse("raptorapp://annulla")); return; }
        String url = web.getUrl();
        String percorso = url == null ? null : Uri.parse(url).getPath();
        if (!modo.isEmpty() || percorso == null
                || percorso.equals("/schermo") || percorso.equals("/accesso")) super.onBackPressed();
        else carica();                          // dal pannello completo si torna alla vista del monitor
    }

    @Override protected void onResume() {
        super.onResume();
        visibile = true;
        web.onResume();
        tuttoSchermo();
        if (daConfermare != null) { Intent i = daConfermare; daConfermare = null; startActivity(i); }
        if (attesaPermesso && puoInstallare()) { attesaPermesso = false; scaricaEInstalla(); }   // tornati dal permesso
        // si torna nell'app: la VPN potrebbe essersi spenta nel frattempo
        if (!controllando && (modo.isEmpty() || modo.equals("errore"))) controlla(true);
    }

    @Override protected void onPause() {
        visibile = false;
        giro++;
        controllando = false;
        dopo.removeCallbacks(riprova);
        CookieManager.getInstance().flush();
        web.onPause();
        super.onPause();
    }

    @Override protected void onDestroy() {
        if (aperta == this) aperta = null;
        giro++;
        dopo.removeCallbacksAndMessages(null);
        web.destroy();
        scheda.destroy();
        super.onDestroy();
    }
}
