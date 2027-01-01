# l'icona: l'occhio del rapace (occhio.webp) nella ruota d'oro della copertina, sul fondo color petrolio
from PIL import Image, ImageDraw, ImageFilter
import math, pathlib
occhio = Image.open('occhio.webp').convert('RGBA'); occhio = occhio.crop(occhio.getchannel('A').point(lambda a: 255 if a > 12 else 0).getbbox())
S = 1080                      # la tela adattiva e di 108 unita: 10 pixel l'una
ORO = (227, 182, 90)


def fondo():
    """Petrolio, piu chiaro al centro."""
    a, b = (19, 82, 95), (4, 20, 26)
    im = Image.new('RGB', (270, 270))
    im.putdata([tuple(round(a[i] + (b[i] - a[i]) * min(1, math.hypot(x - 135, y - 135) / 165)) for i in range(3))
                for y in range(270) for x in range(270)])
    return im.resize((S, S), Image.BICUBIC).convert('RGBA')


def davanti():
    """La ruota e l'occhio: sta tutto nel cerchio di 72 unita che il telefono lascia vedere."""
    F = 2; G = S * F; c = G / 2; u = G / 108
    im = Image.new('RGBA', (G, G), (0, 0, 0, 0)); d = ImageDraw.Draw(im)
    for i in range(48):                                   # i raggi dell'iride
        a = math.radians(i * 7.5); r1 = 32.6 * u; r2 = (35.4 if i % 3 == 0 else 34.4) * u
        d.line((c + r1 * math.cos(a), c + r1 * math.sin(a), c + r2 * math.cos(a), c + r2 * math.sin(a)), fill=ORO + (190,), width=round(.75 * u))
    r = 30.5 * u
    d.ellipse((c - r, c - r, c + r, c + r), fill=(4, 21, 26, 255), outline=ORO + (255,), width=round(1.5 * u))
    largo = round(52 * u)
    o = occhio.resize((largo, round(occhio.height * largo / occhio.width)), Image.LANCZOS)
    o = o.filter(ImageFilter.UnsharpMask(radius=3, percent=70, threshold=2))
    im.alpha_composite(o, (round(c - o.width / 2), round(c - o.height / 2)))
    return im.resize((S, S), Image.LANCZOS)


F_, D_ = fondo(), davanti()
intera = Image.alpha_composite(F_, D_).crop((180, 180, 900, 900))       # quello che si vede: 72 unita
def piena(lato):
    """L'icona gia composta, con gli angoli tondi (Android 7 e la pagina di anteprima)."""
    m = Image.new('L', (720, 720), 0); ImageDraw.Draw(m).rounded_rectangle((0, 0, 719, 719), 164, fill=255)
    x = intera.copy(); x.putalpha(m)
    return x.resize((lato, lato), Image.LANCZOS)
for nome, x in (('mdpi', 1), ('hdpi', 1.5), ('xhdpi', 2), ('xxhdpi', 3), ('xxxhdpi', 4)):
    c = pathlib.Path('res/mipmap-' + nome); c.mkdir(exist_ok=True)
    piena(int(48 * x)).save(c / 'icona.png')
    D_.resize((int(108 * x),) * 2, Image.LANCZOS).save(c / 'icona_davanti.png')
    F_.resize((int(108 * x),) * 2, Image.LANCZOS).convert('RGB').save(c / 'icona_sfondo.png')
piena(512).save('icona-512.png')
