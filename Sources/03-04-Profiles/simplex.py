"""The thirteen-arm map and three generating histories."""
from barrier import *

T=gen()[38]
K=tuple(map(int,'6447607607207'))
P=tuple(tuple(V[k][a]*int(l<=j<=v)for(l,v),k in zip(T,K))
        for j in range(1,8)for a in range(2))
J=[tuple(dot(row,v)for v in zip(*P))for row in D]
C=inv(J)
def lengths(p):
    h0=tuple(dot(a,p)for a in D)
    return tuple(dot(a,h0)for a in C)
def position(v):return tuple(dot(row,v)for row in P)
def price(H0):return sum(m[e]*H0[PAIRS.index(e)]for e in E)
def center(H0):
    rhs=tuple(H0[PAIRS.index(e)]for e in E)+(z,)
    return tuple(dot(a,rhs) for a in M)
def points(p):return [O]+list(zip(p[::2],p[1::2]))
def diam(p):
    y=points(p)
    return max(norm(sub(y[i],y[j]))for i,j in PAIRS)

def canonical(i):
    s={40:'25671034',41:'25634710',43:'25346710'}[i]
    return tuple(max(s.index(str(a)),s.index(str(b)))-1 for a,b in PAIRS)
def alternate(i):
    assert i in(40,43)
    base='256' if i==40 else '25346'
    k=len(base)
    def rank(a,b):
        a,b=map(str,(a,b))
        if a in '017'and b in '017':return k-1 if a=='1'else k
        if i==40 and (a in '34'or b in '34'):return 6 if '4'in (a,b)else 5
        if a in '017'or b in '017':return k+1
        return max(base.index(a),base.index(b))-1
    return tuple(rank(*e)for e in PAIRS)
def matrix(x,h0):return tuple(x[c]for c in h0)
