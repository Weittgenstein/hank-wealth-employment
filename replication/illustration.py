"""Draw the README figure from this paper's table or analytic perturbation."""
from fractions import Fraction
from pathlib import Path
import math
import re
import runpy

root = Path(__file__).resolve().parents[1]
forecast = (root/'manuscript/states.tex').is_file()
assert forecast != (root/'manuscript/distribution.tex').is_file()
out = root/'build'
out.mkdir(exist_ok=True)
ink, muted, rule, blue, red = '#132e43', '#40576a', '#cad6df', '#076b77', '#b34d24'
parts = []

def label(x, y, text, size=16, color=ink, anchor='start', weight=400):
    parts.append(f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" '
                 f'font-weight="{weight}" text-anchor="{anchor}">{text}</text>')

def line(x, y, u, v, color=rule, width=1):
    parts.append(f'<path d="M{x} {y} L{u} {v}" stroke="{color}" stroke-width="{width}"/>')

def path(coords, color):
    points = ' '.join(f'{float(x):.2f},{float(y):.2f}' for x,y in coords)
    parts.append(f'<polyline points="{points}" stroke="{color}" stroke-width="3.5" '
                 'fill="none" stroke-linejoin="round" stroke-linecap="round"/>')

if forecast:
    title = 'What does one more wealth moment buy?'
    desc = 'One-year error bound. Each extra order divides the upper bound by 5.8.'
    label(32,40,title,24,weight=700)
    label(32,69,'Forecast gap in annualized basis points · upper bound on a log scale',17,muted)
    rows = re.findall(r'^(\d+) & ([0-9.]+)',(root/'replication/expected/table.tex').read_text(),re.M)
    assert [int(i) for i,_ in rows] == list(range(2,9))
    X = lambda k: 122 + 107*(k-2)
    Y = lambda v: 209 - 44*math.log10(v)
    envelope = lambda k: 3370*5.8**(-k)
    for v in (100,10,1,.1,.01):
        line(95,Y(v),804,Y(v))
        label(78,Y(v)+6,f'{v:g}',16,muted,'end')
    path([(X(i),Y(envelope(i))) for i in range(2,9)],blue)
    for i,value in rows:
        k = int(i)
        exact = 3370*Fraction(5,29)**k
        assert 0 <= Fraction(value)-exact < Fraction(1,1000)
        x,y = X(k),Y(exact)
        color = red if k==6 else blue
        parts.append(f'<circle cx="{x}" cy="{y:.2f}" r="6" fill="{color}"/>')
        label(x,351,i,17,ink,'middle',600)
        label(x,y-14,value,16,color,'middle',600)
    label(443,383,'Highest moment order within each employment group',17,ink,'middle')
    label(32,423,'Table 1 labels round up to 0.001 bp. The bound assumes an exact proxy solve.',16,muted)
else:
    title = 'Where is the employment assignment unknown?'
    desc = 'Equal signed changes in unemployed mass in two cells with different wealth.'
    label(32,40,title,24,weight=700)
    label(32,69,'Change in unemployed mass within a cell · same vertical scale in all panels',17,muted)
    h = runpy.run_path(str(root/'replication/figures.py'))['third_derivative']
    label(337,117,'Near the borrowing limit',18,ink,'middle',600)
    label(665,117,'Near mean wealth',18,ink,'middle',600)
    for i,y in enumerate((186,313)):
        label(32,y+6,('Low class','High class')[i],18,ink,weight=600)
        for j,x in enumerate((202,530)):
            line(x,y,x+270,y,muted)
            if i==j:
                path([(x+270*t/160, y-87*h(Fraction(t,160))) for t in range(161)],(red,blue)[i])
            else:
                label(x+135,y-13,'Fixed',16,muted,'middle')
            label(x,y+50,'0',14,muted,'middle')
            label(x+270,y+46,'1',14,muted,'middle')
            label(x+135,y+46,'Cell position',14,muted,'middle')
    label(32,407,'The near-mean cell has 49 times the mass. Its local unemployment rate',16,ink)
    label(32,429,'changes by 1/49 as much. Both classes include households that reach zero wealth.',16,ink)
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="840" height="452" viewBox="0 0 840 452" role="img">',
       f'<title>{title}</title><desc>{desc}</desc>',
       '<rect width="840" height="452" fill="#f7fafc" rx="12"/>',
       '<g font-family="DejaVu Sans, Arial, sans-serif">',*parts,'</g></svg>']
(out/'overview.svg').write_text('\n'.join(svg)+'\n', encoding='utf-8')
