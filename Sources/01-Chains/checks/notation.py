"""Independent checks of five notation-sensitive entries of the earlier draft.
Run from this directory with CPython 3.10 or later, without optimizations.
No PDF extraction or OCR is used for the mathematical part.
"""
import json
from itertools import combinations,product
from pathlib import Path
from qfield import Q,r,q,u,alpha
if not __debug__:raise RuntimeError('Keep assertions enabled')
def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
def basis(j,t=('AB','ABC','EF')):
    edge=('A','B','C','D','E','F',*t)[j//8]
    x,y=((1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1))[j%8]
    return tuple((int(c in edge)-int('F' in edge))*z for c in 'ABCDE' for z in (x,y))
def finite_dual(f):
    return max(max(abs(x),abs(y),u*(abs(x)+abs(y)))for x,y in zip(f[::2],f[1::2],strict=True))
I=(3,14,18,30,34,47,52,59,64,13)
def inv(b):
    xa,ya,xb,yb,xc,yc,xd,yd,xe,ye=b
    d=xc-xd+xe
    return (ya+d,-xa-ya+xb-yb-2*d,yc+d,-yd-xe,xe+ye,-xe,-xa-ya+xd-xe,xd-xc,xe-xd,xa+ya-xb+d)
for i,j in enumerate(I):
    assert inv(basis(j))==tuple(int(k==i) for k in range(10))
assert inv(basis(13))[1]==0 and inv(basis(13))[1]-2*basis(13)[2]==2
print('1. Inverse [R,C13] validated. Row 2 uses +x_B.')
w=1-u
m=3*u-2
a=2*q;d=2-r;s=3-2*r
f=(
(-a,d,-s,-1,0,a,-a,-d,a,d,1,-q),
(-a,d,-s,-1,0,a,-q,-1,q,1,1,-q),
(-1,q,-a,-d,a,d,-a,-d,a,d,1,-q),
(-q,1,-d,-d,-1,q,s,-1,a,d,1,-q),
(-q,1,-d,-a,-q,1,q,-1,d,a,q,-1),
(-1,q,-1,q,-1,q,1,-q,1,-q,1,-q),
(-1,q,-1,-q,0,0,0,0,1,q,1,-q),
(-d,a,-q,-1,-d,d,-q,-q,1,q,1,-q))
assert all(sum(Y[::2])==sum(Y[1::2])==0 and finite_dual(Y)<=1 for Y in f)
assert all(sum(Y[2::2])+a==2*a!=0 for Y in f[:2])
print('2. Eight balanced leaf rows. Rows 1,2 require (-a,d) at A.')
g=(-u,u,-w,-1,w,1,-w,-1,w,1,u,-u)
K=(1,1,-1,0,1,0,-1,0,1,0,-1,-1)
out=[finite_dual([x-y+m*l for x,y,l in zip(Y,g,K,strict=True)])for Y in f]
assert out==[5-3*r,3*r-4,5-3*r,3*q,2-r,3-r,1,1]
print('3. All L-minus values',out)
tau=(8*r-11)/7
v=(1,tau,tau,1,-1,-q,-q,-1,(-3-r)/7,(-3+6*r)/7)
V=v+(-sum(v[::2]),-sum(v[1::2]))
h=Q(1)/2+u
P=(-u,u,0,-1,h,Q(1)/2,h+u,-h,2*h+u,1-u,2*h+2*u,-2*u)
assert finite_dual(V)==1 and dot(V,P)==0
J=(0,10,20,21,29,30,35,40,47)
assert all(dot(v,basis(i))==(r if i%2 else 1) for i in J)
print('4. The quotient covector annihilates P and supports nine generating columns.')
from family_verify import verify_native
from six_exact import trees
data=json.loads(Path(__file__).with_name('family.json').read_text())
b=(16-3*r)/119
y=(4+2*r,11*r-6)
num=0
for t in trees():
    key='.'.join(t)
    for left,right,line in verify_native(t,data[key]):
        if left>=b: continue
        high=b if right is None else min(b,right)
        assert left<high
        num+=1
        if key=='CE.ACE.BD': assert line==(4+2*r,4+3*r)
        elif key=='BD.ABD.CE': assert line==y
        else:
            for z in (left,(left+high)/2,high):
                margin=(line[0]-y[0])+(line[1]-y[1])*z
                assert margin>=0 and (margin>0 or z in (0,b))
assert num>=105
print('5. The entire first open interval has runner-up BD.ABD.CE, [4+2r,11r-6].')
