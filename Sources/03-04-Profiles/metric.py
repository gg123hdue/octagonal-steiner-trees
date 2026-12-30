"""Exact octagonal distances and elementary vector operations."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'localbase'))
from quadratic import R,r,q,u
if not __debug__:raise RuntimeError('Use assertions')
o,z=R(1),R()
O=(z,z)
E=(o,z);N=(z,o)
V=(E,(u,u),N,(-u,u),(-o,z),(-u,-u),(z,-o),(u,-u))
H=((o,q),(q,o),(-q,o),(-o,q),(-o,-q),(-q,-o),(q,-o),(o,-q))
L=(3+2*r)/5
def mul(s,v):return tuple(s*x for x in v)
def add(*U):return tuple(map(sum,zip(*U,strict=True)))
def sub(x,y):return add(x,mul(-1,y))
def dot(p,z):return sum(x*y for x,y in zip(p,z,strict=True))
def det(p,z):return p[0]*z[1]-p[1]*z[0]
def norm(p):
    x,y=sorted(map(abs,p))
    return y+q*x
def dual(p):
    x,y=sorted(map(abs,p))
    return max(y,(x+y)*u)
