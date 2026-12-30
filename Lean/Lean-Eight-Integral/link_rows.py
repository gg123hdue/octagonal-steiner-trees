"""Check exact correspondence between the text data and the formal input.
This external cross-check is not used by Lean's kernel."""
from pathlib import Path
import re,os
from check_switch import expanded
from upper_form import price_rows,SPECIAL
from octfield import K
if not __debug__:raise RuntimeError('Enable assertions')
os.chdir(Path(__file__).resolve().parent)
def unscaled(line):
    vals=tuple(K(int(x),int(y),328440)for x,y in re.findall(r'⟨(-?\d+),(-?\d+)⟩',line))
    assert len(vals)==7
    return vals
src=Path('Rows8.lean').read_text('utf-8')
pre,r=src.split('def extra8')
F,A=price_rows('.')
B=[(t,unscaled(s))for t,s in re.findall(r'^  \| (\d+|_) => (.*)$',pre,flags=re.M)]
assert len(B)==98
assert B==[(str(i)if i!=97 else'_',g)for i,g in enumerate(F)]
extra=[(int(i),int(k),unscaled(s))for i,k,s in re.findall(r'^  \| (\d+),(\d+) => (.*)$',r,flags=re.M)]
for i,j,g,_ in expanded('.'):
    assert len(A[i])==100+j
    A[i].append(g)
assert extra==[(i,k,h)for i in SPECIAL for k,h in enumerate(A[i])if k>=98]
print('PASS 98 original rows, six repairs and five switches, scale 328440',flush=True)
