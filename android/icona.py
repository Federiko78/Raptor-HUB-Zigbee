from PIL import Image, ImageDraw
import pathlib
def disegna(lato, fondo):
    S = 1024; im = Image.new('RGBA', (S, S), (0, 0, 0, 0)); d = ImageDraw.Draw(im)
    if fondo: d.rounded_rectangle((0, 0, S-1, S-1), 230, fill=(11, 17, 31, 255))
    k = 1 if fondo else .70                       # l'icona adattiva si ritaglia: il disegno sta al centro
    def P(x, y): return (512+(x-512)*k, 512+(y-512)*k)
    ambra = (255, 200, 87, 255)
    tetto = [P(150, 500), P(512, 190), P(874, 500)]
    d.line(tetto, fill=ambra, width=int(78*k), joint='curve')
    for p in (tetto[0], tetto[2]): d.ellipse((p[0]-39*k, p[1]-39*k, p[0]+39*k, p[1]+39*k), fill=ambra)
    casa = [P(250, 490), P(250, 850), P(774, 850), P(774, 490)]
    d.line(casa, fill=ambra, width=int(78*k), joint='curve')
    for p in (casa[0], casa[3], casa[1], casa[2]): d.ellipse((p[0]-39*k, p[1]-39*k, p[0]+39*k, p[1]+39*k), fill=ambra)
    d.polygon([P(560, 400), P(392, 640), P(505, 640), P(462, 800), P(636, 560), P(520, 560)], fill=(238, 243, 253, 255))
    return im.resize((lato, lato), Image.LANCZOS)
for nome, x in (('mdpi', 1), ('hdpi', 1.5), ('xhdpi', 2), ('xxhdpi', 3), ('xxxhdpi', 4)):
    c = pathlib.Path('res/mipmap-'+nome); c.mkdir(exist_ok=True)
    disegna(int(48*x), True).save(c/'icona.png'); disegna(int(108*x), False).save(c/'icona_davanti.png')
disegna(512, True).save('icona-512.png')
