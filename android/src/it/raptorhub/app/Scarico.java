package it.raptorhub.app;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.net.HttpURLConnection;
import java.net.URL;

/** Chiede a GitHub se c'e una versione nuova dell'app. Solo Java, senza niente di Android. */
final class Scarico {
    static final String DA = "https://raw.githubusercontent.com/Federiko78/Raptor-HUB-Zigbee/main/android/";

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

    private Scarico() { }
}
