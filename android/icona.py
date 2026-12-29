# l'icona e l'occhio del rapace Raptor (occhio.webp)
from PIL import Image, ImageDraw
import pathlib
occhio = Image.open('occhio.webp').convert('RGBA'); occhio = occhio.crop(occhio.getchannel('A').point(lambda a: 255 if a > 12 else 0).getbbox())
def disegna(lato, fondo):
    S = 1024; im = Image.new('RGBA', (S, S), (0, 0, 0, 0))
    if fondo: ImageDraw.Draw(im).rounded_rectangle((0, 0, S-1, S-1), 230, fill=(11, 17, 31, 255))
    largo = int(S*(.88 if fondo else .58))          # l'icona adattiva si ritaglia: il disegno sta al centro
    o = occhio.resize((largo, round(occhio.height*largo/occhio.width)), Image.LANCZOS)
    im.alpha_composite(o, ((S-o.width)//2, (S-o.height)//2))
    return im.resize((lato, lato), Image.LANCZOS)
for nome, x in (('mdpi', 1), ('hdpi', 1.5), ('xhdpi', 2), ('xxhdpi', 3), ('xxxhdpi', 4)):
    c = pathlib.Path('res/mipmap-'+nome); c.mkdir(exist_ok=True)
    disegna(int(48*x), True).save(c/'icona.png'); disegna(int(108*x), False).save(c/'icona_davanti.png')
disegna(512, True).save('icona-512.png')
