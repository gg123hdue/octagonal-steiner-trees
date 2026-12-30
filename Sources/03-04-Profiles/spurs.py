"""Excluding the possible nine-label fans."""
from simplex import *

def reject(Q,C,S,n,U):
    p=C[n]
    if not any(allcircs(S,n)):return 'no balance'
    # The force at p uses only retained old headings. The nearest spoke is uncharged.
    J=tuple((k+4*int(p==e[1]))%8 for e,k in h.items()if p in e and e not in U)
    if all(dot(H[k],V[d[p]])<=0 for k in J):return 'nearest terminal'
    for j,t in zip(C,S):
        if j==p:continue
        for k,g in enumerate(H):
            a=min(dot(g,V[t]),dot(g,V[(t+1)%8]))
            b=max(z,dot(g,V[S[n]]),dot(g,V[(S[n]+1)%8]))
            if a>=b and Q.check(proj(p,j,k),mul(a-b,demand(p,j))):
                return 'two rays'
    for I,w in allcircs(S,-1):
        assert add(*(mul(s,H[S[k]])for k,s in zip(I,w)))==O
        a=add(*(mul(s,proj(p,C[k],S[k]))for k,s in zip(I,w)))
        b=add(*(mul(s,demand(p,C[k]))for k,s in zip(I,w)))
        if Q.check(a,b):return 'circuit'
    return 'remaining'

def final_test(C,S,n,U):
    p=C[n]
    assert p in(2,7)
    e=(1,7)if p==7 else (2,7)
    assert e in U
    a=tuple(row[E.index(e)]for row in M)
    assert tuple(dot(x,a)for x in D)==unit(E.index(e),13)
    assert dot(sub(F1,F0),a)==0
    P=set();N0=set()
    for j,t in enumerate(S):
        if j==n:continue
        assert (3<=t<=7 if p==7 else t in (7,0,1,2,3))
        if t==3:P.add(C[j])
        if t==7:N0.add(C[j])
    assert P and N0
    if p==7:assert P=={0}and N0<={5,6}
    else:assert P=={1}and N0=={5}
    for i in P:
        for j in N0:
            assert dot(proj(i,j,3),a)==((5-4*r)/7 if (i,j)==(0,5)else z)
    return p
