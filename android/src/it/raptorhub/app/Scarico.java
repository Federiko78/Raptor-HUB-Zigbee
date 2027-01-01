package it.raptorhub.app;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.net.HttpURLConnection;
import java.net.URL;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;

/** Prende da GitHub la versione nuova dell'app. Solo Java, senza niente di Android. */
final class Scarico {
    static final String DA = "https://raw.githubusercontent.com/Federiko78/Raptor-HUB-Zigbee/main/android/";
    private static final long TROPPO = 50L * 1024 * 1024;

    interface Avanti { void parte(int percento); }

    private static HttpURLConnection apri(String nome) throws IOException {
        // il numero in coda evita di avere indietro una copia vecchia
        HttpURLConnection c = (HttpURLConnection) new URL(DA + nome + "?t=" + System.currentTimeMillis() / 1000).openConnection();
        c.setConnectTimeout(15000);
        c.setReadTimeout(30000);
        c.setUseCaches(false);
        if (c.getResponseCode() != 200) {
            c.disconnect();
            throw new IOException("GitHub ha risposto " + c.getResponseCode());
        }
        return c;
    }

    /** Il foglietto con il numero dell'ultima versione e le novita. */
    static String foglietto() throws IOException {
        HttpURLConnection c = apri("versione.json");
        try {
            InputStream in = c.getInputStream();
            ByteArrayOutputStream tutto = new ByteArrayOutputStream();
            byte[] pezzo = new byte[4096];
            for (int n; (n = in.read(pezzo)) > 0; ) {
                tutto.write(pezzo, 0, n);
                if (tutto.size() > 100000) throw new IOException("risposta troppo lunga");
            }
            return tutto.toString("UTF-8");
        } finally { c.disconnect(); }
    }

    /** Scarica l'app in un file e controlla che sia arrivata intera e identica a quella annunciata. */
    static void app(File dove, String impronta, long grande, Avanti avanti) throws IOException {
        HttpURLConnection c = apri("RaptorHub.apk");
        try {
            MessageDigest conto;
            try { conto = MessageDigest.getInstance("SHA-256"); }
            catch (NoSuchAlgorithmException e) { throw new IOException(e); }
            InputStream in = c.getInputStream();
            long presi = 0;
            int detto = -1;
            OutputStream out = new FileOutputStream(dove);
            try {
                byte[] pezzo = new byte[16384];
                for (int n; (n = in.read(pezzo)) > 0; ) {
                    out.write(pezzo, 0, n);
                    conto.update(pezzo, 0, n);
                    presi += n;
                    if (presi > TROPPO) throw new IOException("file troppo grande");
                    int parte = grande > 0 ? (int) Math.min(100, presi * 100 / grande) : 0;
                    if (parte != detto) { detto = parte; avanti.parte(parte); }
                }
            } finally { out.close(); }
            StringBuilder esa = new StringBuilder();
            for (byte b : conto.digest()) esa.append(String.format("%02x", b & 255));
            if (!esa.toString().equalsIgnoreCase(impronta)) {
                dove.delete();
                throw new IOException("il file scaricato non corrisponde: riprova tra qualche minuto");
            }
        } finally { c.disconnect(); }
    }

    private Scarico() { }
}
