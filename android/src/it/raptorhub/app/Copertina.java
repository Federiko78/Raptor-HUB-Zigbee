package it.raptorhub.app;

import android.content.Context;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Canvas;
import android.graphics.Paint;
import android.graphics.Path;
import android.graphics.RadialGradient;
import android.graphics.RectF;
import android.graphics.Shader;
import android.graphics.Typeface;
import android.view.View;

/**
 * La copertina dell'app: l'occhio del rapace al centro, con intorno tutto quello che tiene d'occhio in casa,
 * e il nome. E disegnata qui, non e un'immagine: resta nitida su telefono e tablet, in piedi e coricati.
 * Le misure sono quelle di un foglio di riferimento che viene ingrandito quanto basta per stare nello schermo.
 */
public class Copertina extends View {
    private static final String NOME = "Raptor Hub", FRASE = "Vede tutto quello che succede in casa";
    private static final String[] NOMI = {"Fotovoltaico", "Batteria", "Luci", "Prese", "Allarme", "Sensori", "Valvole", "Clima"};
    private static final int ORO = 0xFFE3B65A, CHIARO = 0xFFEEF6F6, SEGNO = 0xFFD7E3E6, ACQUA = 0xFF2D6F78;

    private final boolean tablet;
    private final Bitmap occhio;
    private final Typeface grosso, normale;
    private final Paint pennello = new Paint(Paint.ANTI_ALIAS_FLAG | Paint.FILTER_BITMAP_FLAG | Paint.DITHER_FLAG);
    private final Path[] icone = new Path[8];

    private final String versione;

    public Copertina(Context c, boolean tablet, String versione) {
        super(c);
        this.tablet = tablet;
        this.versione = versione;
        BitmapFactory.Options come = new BitmapFactory.Options();
        come.inScaled = false;
        occhio = BitmapFactory.decodeResource(c.getResources(), R.drawable.occhio, come);
        grosso = Typeface.createFromAsset(c.getAssets(), "ChakraPetch-Bold.ttf");
        normale = Typeface.createFromAsset(c.getAssets(), "ChakraPetch-Regular.ttf");
        for (int i = 0; i < 8; i++) icone[i] = icona(i);
    }

    /** Dove stanno le cose per uno schermo di queste dimensioni. */
    private static final class Foglio {
        float s, x0, y0;                        // ingrandimento e angolo del foglio di riferimento
        float cx, cy, raggio, nodo, segno, occhio;
        float titolo, frase;                    // grandezze delle scritte
        boolean coricato, nomi;
    }

    private Foglio foglio(int w, int h) {
        Foglio f = new Foglio();
        f.coricato = w > h;
        float largo, alto;
        if (!f.coricato) {
            largo = 390; alto = 760;
            f.cx = 195; f.cy = 292; f.raggio = 156; f.nodo = 28; f.segno = 30; f.occhio = 176;
            f.titolo = 52; f.frase = 19; f.nomi = tablet;
        } else if (tablet) {
            largo = 1280; alto = 800;
            f.cx = 880; f.cy = 388; f.raggio = 268; f.nodo = 44; f.segno = 46; f.occhio = 300;
            f.titolo = 80; f.frase = 28; f.nomi = true;
        } else {
            largo = 960; alto = 540;
            f.cx = 700; f.cy = 270; f.raggio = 215; f.nodo = 37; f.segno = 39; f.occhio = 244;
            f.titolo = 64; f.frase = 26; f.nomi = false;
        }
        f.s = Math.min(w / largo, h / alto);
        f.x0 = (w - largo * f.s) / 2;
        f.y0 = (h - alto * f.s) / 2;
        return f;
    }

    /** Dove mettere la riga con la rotella: {coricato 0/1, sinistra, alto, larghezza, grandezza del testo}. */
    float[] postoStato(int w, int h) {
        Foglio f = foglio(w, h);
        if (!f.coricato) return new float[]{0, 0, 0, w, Math.max(13 * densita(), 15 * f.s)};
        float sinistra = f.x0 + (tablet ? 76 : 50) * f.s;
        float sopra = f.y0 + (tablet ? 466 : 356) * f.s;
        return new float[]{1, sinistra, sopra, (tablet ? 480 : 380) * f.s, Math.max(13 * densita(), (tablet ? 19 : 21) * f.s)};
    }

    private float densita() { return getResources().getDisplayMetrics().density; }

    @Override protected void onDraw(Canvas tela) {
        int w = getWidth(), h = getHeight();
        if (w <= 0 || h <= 0) return;
        Foglio f = foglio(w, h);
        float cx = f.x0 + f.cx * f.s, cy = f.y0 + f.cy * f.s;

        // il fondo color petrolio, piu chiaro dietro l'occhio
        float lontano = (float) Math.hypot(Math.max(cx, w - cx), Math.max(cy, h - cy));
        pennello.setStyle(Paint.Style.FILL);
        pennello.setColor(0xFF000000);
        pennello.setShader(new RadialGradient(cx, cy, lontano,
                new int[]{0xFF11424C, 0xFF0A2A32, 0xFF04141A}, new float[]{0, .38f, 1}, Shader.TileMode.CLAMP));
        tela.drawRect(0, 0, w, h, pennello);
        pennello.setShader(null);

        tela.save();
        tela.translate(f.x0, f.y0);
        tela.scale(f.s, f.s);
        ruota(tela, f);
        scritte(tela, f);
        tela.restore();

        // quale app e installata, in piccolo: in fondo se in piedi, sotto la scritta a sinistra se coricato
        float grande = f.coricato ? Math.max(12 * densita(), (tablet ? 17 : 18) * f.s) : (tablet ? 14 : 12.5f) * densita();
        carattere(normale, grande, f.coricato ? Paint.Align.LEFT : Paint.Align.CENTER);
        pieno(0xFF9FBFC4);
        if (f.coricato) tela.drawText(versione, f.x0 + (tablet ? 76 : 50) * f.s, f.y0 + (tablet ? 750 : 506) * f.s, pennello);
        else tela.drawText(versione, w / 2f, h - 11 * densita(), pennello);
    }

    private void ruota(Canvas tela, Foglio f) {
        float cx = f.cx, cy = f.cy, R = f.raggio;
        // i raggi dell'iride
        tratto(ORO, 115, 1.5f);
        for (int i = 0; i < 72; i++) {
            double a = Math.toRadians(i * 5);
            float r1 = R * .70f, r2 = R * (i % 3 != 0 ? .80f : .86f);
            tela.drawLine(cx + r1 * (float) Math.cos(a), cy + r1 * (float) Math.sin(a),
                    cx + r2 * (float) Math.cos(a), cy + r2 * (float) Math.sin(a), pennello);
        }
        float[] x = new float[8], y = new float[8];
        for (int i = 0; i < 8; i++) {
            double a = Math.toRadians(-90 + 45 * i);
            x[i] = cx + R * (float) Math.cos(a);
            y[i] = cy + R * (float) Math.sin(a);
        }
        tratto(ACQUA, 255, 1.5f);
        tela.drawCircle(cx, cy, R, pennello);
        tratto(ACQUA, 90, 1);                               // la rete tra i dispositivi
        for (int i = 0; i < 8; i++) tela.drawLine(x[i], y[i], x[(i + 3) % 8], y[(i + 3) % 8], pennello);
        pieno(0xFF04151A);
        tela.drawCircle(cx, cy, R * .66f, pennello);
        tratto(ORO, 255, 2);
        tela.drawCircle(cx, cy, R * .66f, pennello);

        for (int i = 0; i < 8; i++) {
            pieno(0xFF0B2B33);
            tela.drawCircle(x[i], y[i], f.nodo, pennello);
            tratto(ORO, 255, 1.5f);
            tela.drawCircle(x[i], y[i], f.nodo, pennello);
            tela.save();
            tela.translate(x[i] - f.segno / 2, y[i] - f.segno / 2);
            tela.scale(f.segno / 24, f.segno / 24);
            tratto(SEGNO, 255, 1.7f);
            tela.drawPath(icone[i], pennello);
            tela.restore();
            if (f.nomi) {
                float grande = f.coricato ? 17 : 12.5f, sotto = y[i] + f.nodo + (f.coricato ? 22 : 16);
                carattere(normale, grande, Paint.Align.CENTER);
                tratto(0xFF06232A, 255, f.coricato ? 6 : 5);      // un bordo scuro stacca il nome dalle linee
                tela.drawText(NOMI[i], x[i], sotto, pennello);
                pieno(0xFFB9D0D4);
                tela.drawText(NOMI[i], x[i], sotto, pennello);
            }
        }

        float largo = f.occhio, alto = largo * occhio.getHeight() / occhio.getWidth();
        pieno(0xFFFFFFFF);
        tela.drawBitmap(occhio, null, new RectF(cx - largo / 2, cy - alto / 2, cx + largo / 2, cy + alto / 2), pennello);
    }

    private void scritte(Canvas tela, Foglio f) {
        if (!f.coricato) {
            carattere(grosso, f.titolo, Paint.Align.CENTER);
            pieno(CHIARO);
            tela.drawText(NOME, 195, 564, pennello);
            carattere(normale, f.frase, Paint.Align.CENTER);
            stringi(FRASE, 362);
            pieno(ORO);
            tela.drawText(FRASE, 195, 602, pennello);
            return;
        }
        float sinistra = tablet ? 76 : 50;
        carattere(grosso, f.titolo, Paint.Align.LEFT);
        pieno(CHIARO);
        tela.drawText(NOME, sinistra, tablet ? 332 : 236, pennello);
        carattere(normale, f.frase, Paint.Align.LEFT);
        stringi("Vede tutto quello", tablet ? 470 : 390);
        pieno(ORO);
        tela.drawText("Vede tutto quello", sinistra, tablet ? 389 : 288, pennello);
        tela.drawText("che succede in casa", sinistra, tablet ? 427 : 324, pennello);
    }

    private void pieno(int colore) {
        pennello.setStyle(Paint.Style.FILL);
        pennello.setColor(colore);
    }

    private void tratto(int colore, int opaco, float spesso) {
        pennello.setStyle(Paint.Style.STROKE);
        pennello.setStrokeCap(Paint.Cap.ROUND);
        pennello.setStrokeJoin(Paint.Join.ROUND);
        pennello.setStrokeWidth(spesso);
        pennello.setColor(colore);
        pennello.setAlpha(opaco);
    }

    private void carattere(Typeface quale, float grande, Paint.Align dove) {
        pennello.setTypeface(quale);
        pennello.setTextSize(grande);
        pennello.setTextAlign(dove);
    }

    /** Se la riga e piu larga del posto che ha, rimpicciolisce i caratteri. */
    private void stringi(String testo, float posto) {
        float largo = pennello.measureText(testo);
        if (largo > posto) pennello.setTextSize(pennello.getTextSize() * posto / largo);
    }

    /** Le icone, disegnate in un quadrato di 24 per 24. */
    private static Path icona(int quale) {
        Path p = new Path();
        switch (quale) {
            case 0:                                     // sole
                p.addCircle(12, 12, 4.5f, Path.Direction.CW);
                riga(p, 12, 2, 12, 5); riga(p, 12, 19, 12, 22); riga(p, 2, 12, 5, 12); riga(p, 19, 12, 22, 12);
                riga(p, 5, 5, 7, 7); riga(p, 17, 17, 19, 19); riga(p, 19, 5, 17, 7); riga(p, 7, 17, 5, 19);
                break;
            case 1:                                     // batteria
                p.addRoundRect(new RectF(6, 5, 18, 22), 2, 2, Path.Direction.CW);
                riga(p, 10, 2, 14, 2); riga(p, 9, 17, 15, 17); riga(p, 9, 13, 15, 13);
                break;
            case 2:                                     // lampadina
                p.moveTo(9, 16);
                p.cubicTo(9, 14, 6, 12.5f, 6, 8.5f);
                p.arcTo(new RectF(6, 2.5f, 18, 14.5f), 180, 180);
                p.cubicTo(18, 12.5f, 15, 14, 15, 16);
                p.close();
                riga(p, 9, 19, 15, 19); riga(p, 10, 22, 14, 22);
                break;
            case 3:                                     // presa
                p.addRoundRect(new RectF(3, 3, 21, 21), 5, 5, Path.Direction.CW);
                riga(p, 9, 10, 9, 14); riga(p, 15, 10, 15, 14);
                break;
            case 4:                                     // scudo
                p.moveTo(12, 3);
                p.lineTo(20, 6); p.lineTo(20, 12);
                p.cubicTo(20, 17, 16.5f, 20, 12, 21);
                p.cubicTo(7.5f, 20, 4, 17, 4, 12);
                p.lineTo(4, 6);
                p.close();
                p.moveTo(8.5f, 12); p.lineTo(11, 14.5f); p.lineTo(15.5f, 9.5f);
                break;
            case 5:                                     // sensore di movimento
                p.addCircle(7, 12, 3, Path.Direction.CW);
                p.addArc(new RectF(1.5f, 6, 13.5f, 18), -42, 84);
                p.addArc(new RectF(-3.5f, 1, 18.5f, 23), -40, 80);
                break;
            case 6:                                     // termosifone
                p.addRoundRect(new RectF(3, 5, 21, 18), 2.5f, 2.5f, Path.Direction.CW);
                riga(p, 7.5f, 8, 7.5f, 15); riga(p, 12, 8, 12, 15); riga(p, 16.5f, 8, 16.5f, 15);
                riga(p, 6, 18, 6, 21); riga(p, 18, 18, 18, 21);
                break;
            default:                                    // termometro
                p.moveTo(10, 14);
                p.lineTo(10, 5);
                p.arcTo(new RectF(10, 3, 14, 7), 180, 180);
                p.lineTo(14, 14);
                p.arcTo(new RectF(8, 13.46f, 16, 21.46f), -60, 300);
                p.close();
                riga(p, 12, 9, 12, 17);
        }
        return p;
    }

    private static void riga(Path p, float x1, float y1, float x2, float y2) {
        p.moveTo(x1, y1);
        p.lineTo(x2, y2);
    }
}
