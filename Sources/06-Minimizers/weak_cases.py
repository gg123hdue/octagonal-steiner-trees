"""Eight zero-charge graphs. Verify arm identities and all histories,
including disconnected and tied mergers, without a geometry solver.
"""
from chord import *
from frames import pathseq
BAD=[('02347367',s,h)for s,W in(
    ('152346',('7703642025320','7703642125320','6703642025320','6703642125320')),
    ('421365',('6170320721532','6170321721532','7170320721532','7170321721532')))for h in W]
STAR=('00236447','651243','5772132071032')

def normal(seed):
    d,tri,n=info(seed)
    def orient(j,k,m):
        w=tuple((m+k*d[(j+k*i)%8])%8 for i in range(8))
        C={}
        for (a,b),f in n.items():
            i=(k*(a-j))%8;y=(k*(b-j))%8
            s=(m+k*f-(1 if k==-1 else 0)+(4 if y<i else 0))%8
            C[min(i,y),max(i,y)]=s
        return w,tuple(sorted(C.items()))
    return min(orient(j,k,m)for k in (-1,1)for m in ((6,2)if k==-1 else(0,4))for j in range(8))

def restricted(c,j):
    @lru_cache(None)
    def visit(P):
        if len(set(P))==1:return ((),)
        crossing=sum(a for (i,k),a in c.items()if P[i]!=P[k])
        ok=(P[2]==P[3])==(P[3]==P[5]) and (P[5]==P[6])==(P[6]==P[7])
        ok=ok and (P[1]!=P[j] or P[1]==P[5])
        if not ok:crossing=R(9)
        nexts=[]
        for a,b in combinations(set(P),2):
            nexts.extend(visit(tuple(a if w==b else w for w in P)))
        return tuple((crossing,)+x for x in pareto(nexts))
    return sorted(visit(tuple(range(8))))

def exceptional(graphs):
    assert set(graphs)==set(BAD+[STAR])
    assert {normal(w)for w in BAD}=={normal(w)for w in BAD[:4]}
    assert normal(star)==normal(STAR)
    assert info(STAR)[0]==info(star)[0][5:]+info(star)[0][:5]
    t,m=graph(star)
    def shift(e):return tuple(sorted((i+3)%8 for i in e))
    assert (t,{shift(e):v for e,v in m.items()})==graphs[STAR]
    assert shift((1,3))==(4,6)
    for w in BAD+[STAR]:
        d,tri,h=info(w)
        t,c=graphs[w]
        F=[O]*8
        for e,v in c.items():
            g=mul(v,H[h[e]])
            F[e[0]]=add(F[e[0]],g);F[e[1]]=sub(F[e[1]],g)
        assert F==[force(i,t)for i in d]
    out=[]
    X=pathseq(tuple(map(int,BAD[0][0])))
    P=sorted(set(p[:i]for p in X for i in range(1,len(p)+1)))
    assert len(P)==13
    def unit(p):return tuple(o if p==x else z for x in P)
    a,b,d,e=[unit(x)for x in ((4,6,4,3),(4,6,4,6),(4,6,4),(4,6,7))]
    for seed,j in zip(BAD[:4],(2,7,2,7)):
        t,c=graphs[seed]
        assert t==2-r
        assert graphs[seed]==graphs[BAD[BAD.index(seed)//2*2]]
        h=info(seed)[2]
        def proj(i,k,v):
            return tuple(dot(V[p[-1]],v)*(int(X[i][:len(p)]==p)-int(X[k][:len(p)]==p))for p in P)
        def L(i,k):return proj(i,k,H[h[i,k]])
        assert (h[2,3],h[3,5])==(0,4)
        assert L(5,6)==add(a,b)
        assert L(6,7)==add(b,mul(q,sub(d,e)))
        assert h[6,7]==5 and proj(6,7,(o,-o))==sub(sub(b,d),mul(r,e))
        assert L(5,7)==add(a,d,e)
        if j==2:
            assert (h[1,2],h[1,5])==(7,0)
            assert add(sub(L(1,2),L(1,5)),sub(L(2,3),L(3,5)))==proj(1,2,sub(H[7],H[0]))
        else:
            assert h[1,5]==1
            assert add(sub(L(1,7),L(1,5)),mul(r,sub(L(1,7),L(5,7))))==add(
                proj(1,5,(-r,r)),sub(L(5,6),L(6,7)),mul(1-q,e))
        rows=restricted(c,j)
        assert len(rows)==(3 if j==2 else 4)
        out+=rows
    print('Eight zero-charge frames reduce to four words.',flush=True)
    return out
