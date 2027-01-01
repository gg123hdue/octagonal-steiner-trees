"""Three single-point tests are necessary and sufficient on the supplied 811 lists.

Only the Python standard library is needed. Run with assertions enabled.
polynomial_all.py also checks identity with its complete span-survivor table.
"""
from itertools import combinations
from functools import cache
from pathlib import Path
import json
import sys

if not __debug__ or sys.version_info<(3,11):
    raise SystemExit('Use Python 3.11+ with assertions enabled.')

root=Path(__file__).resolve().parent
edges=[(s[i],s[j]) for s in ((0,1,2,3,4,5),(2,6,7,8,9,10))
       for i,j in combinations(range(6),2) if j-i<=2]+[(4,7),(0,6)]

@cache
def column(t):
    assert 0<t<2**20 and t.bit_count()==10
    parts=list(range(11))
    for j,(u,v) in enumerate(edges):
        if t>>j&1:
            a,b=parts[u],parts[v]
            assert a!=b
            parts=[a if x==b else x for x in parts]
    assert len(set(parts))==1
    return (1,)+tuple(t>>j & 1 for j in range(20))

def allowed(t,k):
    v=column(t)
    X,Y,A,T=v[19],v[20],1-v[1],2-sum(v[7:10])
    assert T>=0
    return (X+Y,Y+T,T+A,A+X)[k]==0  # O, H, C, Y

def positive(a,b):
    return (a if a*a>2*b*b else b)>0

def verify(lists=None,targets=None):
    L=[tuple(map(int,row.split())) for row in
       (root/'survivors.txt').read_text(encoding='ascii').splitlines()]
    D=json.loads((root/'triplet.json').read_text(encoding='ascii'))
    B=D['targets']
    assert len(L)==811 and L==sorted(set(L))
    assert all(len(t)==12 and t==tuple(sorted(set(t))) for t in L)
    assert len(B)==4 and all(len(row)==21 for row in B)
    assert all(len(p)==2 and all(type(a)==int for a in p) for row in B for p in row)
    assert all(row[0]==[196,28]for row in B)
    if lists is not None:
        assert L==sorted(tuple(sorted(t))for t in lists)
    if targets is not None:
        assert B==[[list(pair)for pair in row]for row in targets]

    # A positive target excess and nonpositive excess on every permitted
    # column rule out the given list. Count each list only at the first hit.
    tests=[(1,(2,11),(1,10)),(0,(2,3),(0,15)),(1,(0,6),(1,17))]
    remaining=set(range(len(L)))
    counts=[]
    for k,u,v in tests:
        def delta(z):
            return sum(z[j]for j in u)-sum(z[j]for j in v)
        assert positive(*map(delta,zip(*B[k])))
        hit={i for i in remaining if all(delta(column(t))<=0 for t in L[i] if allowed(t,k))}
        counts.append(len(hit))
        remaining-=hit
    assert not remaining and counts==[346,253,212]

    # For each of three pairs and four vertices, multiply out the supplied
    # positive combination. Targets have scale 280, so physical masses are
    # (a+b sqrt(2))/(280*d). All 21 entries are checked, including total mass.
    I=D['lists']
    assert I==[18,225,463]
    for (i,j),row in zip(combinations(I,2),D['weights'],strict=True):
        pool=set(L[i-1]) | set(L[j-1])
        assert len(row)==4
        for k,(d,w) in enumerate(row):
            assert type(d)==int and d>0
            assert len(w)==len({t for t,a,b in w})
            assert all(all(type(e)==int for e in (t,a,b))and
                       t in pool and allowed(t,k) and positive(a,b) for t,a,b in w)
            for h,(r,s) in enumerate(B[k]):
                assert sum(column(t)[h]*a for t,a,b in w)==d*r
                assert sum(column(t)[h]*b for t,a,b in w)==d*s
    print('PASS three tests',counts,'and 12 pooled vertex representations on lists',I)

if __name__=='__main__':verify()
