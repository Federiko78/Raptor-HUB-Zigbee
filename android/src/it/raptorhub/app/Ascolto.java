package it.raptorhub.app;

import org.json.JSONArray;
import org.json.JSONException;
import org.json.JSONObject;

import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.net.HttpURLConnection;
import java.net.URL;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

/**
 * Aspetta l'allarme: dalla Raspberry ("diretta") o dal servizio ntfy ("app").
 * Non usa nulla di Android, cosi si prova anche su un computer.
 */
final class Ascolto implements Runnable {
    static final int OK = 0, IRRAGGIUNGIBILE = 1, ACCESSO = 2, PANNELLO_VECCHIO = 3;
    private static final long RILEGGI_OGNI = 5 * 60 * 1000;     // con ntfy la scelta del pannello si rilegge ogni tanto
    private static final long ALLARME_VALIDO = 2 * 3600;        // secondi: oltre, un avviso arretrato non suona

    /** Quello che serve dal telefono. */
    interface Ospite {
        String indirizzo();
        String biscotto();
        String telefono();
        String leggi(String chiave);
        void scrivi(String chiave, String valore);
        void suona(String sigla, String titolo, String testo);
        void ferma(String sigla);
        void stato(int stato);
    }

    static final class Risposta extends IOException {
        final int codice;
        Risposta(int codice) { super("risposta " + codice); this.codice = codice; }
    }

    private final Ospite ospite;
    private volatile boolean fine;
    private volatile HttpURLConnection aperta;
    private volatile long letto;                    // ultima lettura della scelta sulla Raspberry
    private volatile boolean rilegge;
    private int versione;
    private int pausa = 3;

    Ascolto(Ospite ospite) { this.ospite = ospite; }

    void chiudi() { fine = true; riconnetti(); }

    /** Chiude la connessione in corso: il giro riparte con le scelte di adesso. */
    void riconnetti() {
        versione = 0;
        final HttpURLConnection c = aperta;
        synchronized (this) { notifyAll(); }
        if (c != null) new Thread() {
            @Override public void run() { try { c.disconnect(); } catch (RuntimeException ignorata) { } }
        }.start();
    }

    @Override public void run() {
        while (!fine) {
            try {
                String via = ospite.leggi("via");
                if (via.equals("app") && !ospite.leggi("canale").isEmpty()) ascoltaNtfy();
                else {
                    chiediRaspberry(via.equals("diretta") ? 50 : 0);
                    if (!ospite.leggi("via").equals("diretta") && !ospite.leggi("via").equals("app")) aspetta(60);
                }
                pausa = 3;
            } catch (Risposta e) {
                if (fine) break;
                ospite.stato(e.codice == 401 ? ACCESSO : e.codice == 404 ? PANNELLO_VECCHIO : IRRAGGIUNGIBILE);
                aspetta(e.codice == 429 ? 300 : 60);
            } catch (IOException e) {
                sbagliato();
            } catch (JSONException e) {
                sbagliato();
            } catch (RuntimeException e) {          // disconnect() a meta lettura puo finire cosi
                sbagliato();
            }
        }
    }

    private void sbagliato() {
        if (fine) return;
        ospite.stato(IRRAGGIUNGIBILE);
        aspetta(pausa);
        pausa = Math.min(pausa * 2, 60);
    }

    private synchronized void aspetta(int secondi) {
        if (fine) return;
        try { wait(secondi * 1000L); } catch (InterruptedException e) { fine = true; }
    }

    private HttpURLConnection apri(String indirizzo, int attesa) throws IOException {
        HttpURLConnection c = (HttpURLConnection) new URL(indirizzo).openConnection();
        c.setConnectTimeout(10000);
        c.setReadTimeout(attesa * 1000);
        c.setUseCaches(false);
        c.setInstanceFollowRedirects(false);
        return c;
    }

    private static String tutto(InputStream f) throws IOException {
        BufferedReader r = new BufferedReader(new InputStreamReader(f, "UTF-8"));
        StringBuilder t = new StringBuilder();
        for (String riga; (riga = r.readLine()) != null; ) t.append(riga).append('\n');
        r.close();
        return t.toString();
    }

    /** La scelta fatta nel pannello e, se e diretta, quello che sta suonando. */
    void chiediRaspberry(int attesa) throws IOException, JSONException {
        HttpURLConnection c = apri("http://" + ospite.indirizzo() + "/api/app/avvisi?da=" + (attesa > 0 ? versione : 0)
                + "&attesa=" + attesa + "&tel=" + ospite.telefono(), attesa + 15);
        c.setRequestProperty("User-Agent", "RaptorApp/1.3");
        String biscotto = ospite.biscotto();
        if (!biscotto.isEmpty()) c.setRequestProperty("Cookie", biscotto);
        if (attesa > 0) aperta = c;
        try {
            int codice = c.getResponseCode();
            if (codice != 200) throw new Risposta(codice);
            JSONObject s = new JSONObject(tutto(c.getInputStream()));
            letto = System.currentTimeMillis();
            applica(s);
            versione = s.optInt("versione");
            ospite.stato(OK);
        } finally {
            if (attesa > 0) aperta = null;
            c.disconnect();
        }
    }

    private void applica(JSONObject s) {
        String via = s.optString("via"), server = s.optString("server"), canale = s.optString("canale");
        boolean cambiata = !via.equals(ospite.leggi("via")), altro = !canale.equals(ospite.leggi("canale"));
        String attuale = ospite.leggi("suona");
        if (altro) {                                // canale nuovo: si parte da adesso
            ospite.scrivi("ultimo", "");
            ospite.scrivi("dal", String.valueOf(System.currentTimeMillis() / 1000));
        }
        ospite.scrivi("via", via);
        ospite.scrivi("server", server);
        ospite.scrivi("canale", canale);
        ospite.scrivi("pannello", s.optString("pannello"));
        if (s.has("come")) {                         // come avvisare: si sceglie nel pannello, in Allarme
            ospite.scrivi("come", s.optString("come"));
            ospite.scrivi("suono", s.optString("suono"));
            ospite.scrivi("forte", s.optBoolean("forte", true) ? "1" : "0");
        }
        if (cambiata && !attuale.isEmpty()) smetti(attuale);
        if (via.equals("diretta")) {
            JSONArray a = s.optJSONArray("suonano");
            Set<String> ci = new HashSet<String>();
            for (int n = 0; a != null && n < a.length(); n++) {
                JSONObject x = a.optJSONObject(n);
                if (x == null) continue;
                ci.add(x.optString("sigla"));
                allarme(x.optString("sigla"), x.optString("titolo"), x.optString("testo"));
            }
            attuale = ospite.leggi("suona");
            if (!attuale.isEmpty() && !ci.contains(attuale)) smetti(attuale);
        }
        if (cambiata || altro) riconnetti();
    }

    private boolean gestita(String sigla) { return ("," + ospite.leggi("gestite") + ",").contains("," + sigla + ","); }

    private void segna(String sigla) {
        if (sigla.isEmpty() || gestita(sigla)) return;
        String[] prima = ospite.leggi("gestite").split(",");
        StringBuilder t = new StringBuilder(sigla);
        for (int n = 0; n < prima.length && n < 19; n++) if (!prima[n].isEmpty()) t.append(',').append(prima[n]);
        ospite.scrivi("gestite", t.toString());
    }

    /** Ogni allarme suona una volta sola, anche se lo si rivede. */
    private void allarme(String sigla, String titolo, String testo) {
        if (sigla.isEmpty() || gestita(sigla)) return;
        segna(sigla);
        ospite.scrivi("suona", sigla);
        ospite.suona(sigla, titolo, testo);
    }

    private void smetti(String sigla) {
        if (!sigla.equals(ospite.leggi("suona"))) return;
        ospite.scrivi("suona", "");
        ospite.ferma(sigla);
    }

    private static String sigla(JSONObject m) {
        String s = m.optString("sequence_id");
        return s.isEmpty() ? m.optString("id") : s;
    }

    private static boolean togli(JSONObject m) {
        return m.optString("event").equals("message_clear") || m.optString("event").equals("message_delete");
    }

    /** Un gruppo di righe di ntfy: un allarme gia tolto dentro lo stesso gruppo non suona. */
    private void messaggi(List<JSONObject> gruppo) {
        Set<String> tolti = new HashSet<String>();
        for (JSONObject m : gruppo) if (togli(m)) tolti.add(sigla(m));
        for (JSONObject m : gruppo) {
            if (togli(m)) { segna(sigla(m)); smetti(sigla(m)); }
            else if (m.optString("event").equals("message") && !tolti.contains(sigla(m)) && m.optInt("priority", 3) >= 5
                    && System.currentTimeMillis() / 1000 - m.optLong("time") < ALLARME_VALIDO)
                allarme(sigla(m), m.optString("title"), m.optString("message"));
            else if (!m.optString("event").equals("message")) continue;
            if (!m.optString("id").isEmpty()) ospite.scrivi("ultimo", m.optString("id"));
        }
    }

    private void rileggiSeServe() {
        if (rilegge || System.currentTimeMillis() - letto < RILEGGI_OGNI) return;
        rilegge = true;
        new Thread() {
            @Override public void run() {
                try { chiediRaspberry(0); }
                catch (IOException e) { letto = System.currentTimeMillis() - RILEGGI_OGNI + 60000; }  // fuori casa: si riprova
                catch (JSONException e) { letto = System.currentTimeMillis(); }
                finally { rilegge = false; }
            }
        }.start();
    }

    /** Da dove riprendere: dall'ultimo avviso visto o, se non ne e mai arrivato uno, da quando c'e il canale. */
    private String da() {
        String ultimo = ospite.leggi("ultimo"), dal = ospite.leggi("dal");
        if (!ultimo.isEmpty()) return ultimo;
        if (!dal.isEmpty()) return dal;
        ospite.scrivi("dal", String.valueOf(System.currentTimeMillis() / 1000 - 600));
        return "10m";
    }

    private void ascoltaNtfy() throws IOException, JSONException {
        rileggiSeServe();
        String canale = ospite.leggi("canale"), base = ospite.leggi("server") + canale + "/json?since=";
        // prima gli arretrati tutti insieme, poi si resta in ascolto
        HttpURLConnection c = apri(base + da() + "&poll=1", 30);
        try {
            if (c.getResponseCode() != 200) throw new Risposta(c.getResponseCode() == 429 ? 429 : 0);
            List<JSONObject> gruppo = new ArrayList<JSONObject>();
            for (String riga : tutto(c.getInputStream()).split("\n"))
                if (!riga.isEmpty()) gruppo.add(new JSONObject(riga));
            messaggi(gruppo);
        } finally {
            c.disconnect();
        }
        c = apri(base + da(), 100);
        aperta = c;
        try {
            if (c.getResponseCode() != 200) throw new Risposta(c.getResponseCode() == 429 ? 429 : 0);
            ospite.stato(OK);
            BufferedReader r = new BufferedReader(new InputStreamReader(c.getInputStream(), "UTF-8"));
            for (String riga; !fine && (riga = r.readLine()) != null; ) {
                ospite.stato(OK);
                pausa = 3;
                if (riga.isEmpty()) continue;
                List<JSONObject> gruppo = new ArrayList<JSONObject>();
                gruppo.add(new JSONObject(riga));
                messaggi(gruppo);
                rileggiSeServe();
                if (!ospite.leggi("via").equals("app") || !ospite.leggi("canale").equals(canale)) return;
            }
            if (!fine) throw new IOException("connessione chiusa");
        } finally {
            aperta = null;
            c.disconnect();
        }
    }
}
