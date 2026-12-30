"""Pure-frame equilibrium and suffix comparisons."""
from pathlib import Path
from metric import *
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
ROOT=Path(__file__).resolve().parent
def decode(row):return tuple(R(*map(int,v.split(':')))for v in row.split())
def force(j,v):
    A=((o,v-q),(-v,r-v),(v-1,-o))
    for k in range(3):
        if j==3*k:return A[k]
        if j==(3*k+4)%8:return mul(-1,A[k])
    raise ValueError(j)
def info(data):
    # Six internal split labels in preorder, 13 support indices in postorder.
    dirs,splits,heads=[list(map(int,s)) for s in data]
    assert len(dirs)==8 and sorted(splits)==list(range(1,7))
    assert len(heads)==13 and max(heads)<8
    assert set(dirs)<={0,2,3,4,6,7}
    tri={}
    seq=[]
    def make(a,b):
        if a+1<b:
            k=splits.pop(0)
            assert a<k<b
            make(a,k);make(k,b)
            tri[a,b]=k
        seq.append((a,b))
    make(0,7)
    assert len(seq)==13 and len(tri)==6
    return dirs,tri,dict(zip(seq,heads))

def solve(dirs,tri,rays,v):
    F=[force(i,v)for i in dirs]
    assert add(*F)==O
    P={(i,i+1):add(*F[:i+1])for i in range(7)}
    mux={}
    for (a,b),k in tri.items():
        l,s=(a,k),(k,b)
        f,g=H[rays[l]],H[rays[s]]
        t=det(f,g)
        assert t!=0
        d=sub(P[l],P[s])
        mux[l]=det(d,g)/t
        mux[s]=det(d,f)/t
        P[a,b]=sub(P[l],mul(mux[l],f))
        assert P[a,b]==sub(P[s],mul(mux[s],g))
    h=H[rays[0,7]]
    mux[0,7]=dot(P[0,7],h)/dot(h,h)
    return mux,det(P[0,7],h)
def graph(seed):
    d,t,h=info(seed)
    low=1-q;high=2*q
    _,A=solve(d,t,h,low)
    _,B=solve(d,t,h,high)
    assert A!=B and A*B<=0
    v=(low*B-high*A)/(B-A)
    c,e=solve(d,t,h,v)
    assert e==0 and low<v<high and min(c.values())>0
    leaves=[O]*8
    for i,j in h:
        val=mul(c[i,j],H[h[i,j]])
        leaves[i]=add(leaves[i],val)
        leaves[j]=sub(leaves[j],val)
    assert leaves==[force(i,v)for i in d]
    assert all(dual(x)==1 for x in leaves)
    return v,c
def suffix(A):
    return tuple(sum(A[i:])for i in range(len(A)))
def pareto(rows):
    keep=[]
    for row in rows:
        if any(all(a<=b for a,b in zip(x,row))for x in keep):continue
        keep=[x for x in keep if not all(a<=b for a,b in zip(row,x))]
        keep.append(row)
    return tuple(keep)
def encode(x):return [x.a,x.b,x.d]
def witness(t):
    assert len(t)>0 and all(len(v)==3 and all(type(a)is int for a in v)for v in t)
    return tuple(R(*v)for v in t)

