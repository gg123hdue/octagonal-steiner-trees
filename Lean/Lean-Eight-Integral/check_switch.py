"""Read the five new upper witnesses independently of all branch data."""
from check_upper import *
from collections import Counter
if not __debug__:raise RuntimeError('Enable assertions')
def expanded(src):
    F,A=price_rows(src)
    E0=[E[0]]+[sub(E[j],E[j-1])for j in range(1,7)]
    c,d,e,t=(8-5*R)/7,(3-R)/7,(4*R-5)/7,(13*R-18)/28
    assert c>0 and e>0 and t>0 and c+e==d
    B={40:[add(F[40],scale(c,E0[3])),sub(sub(A[40][99],scale(e,E0[3])),scale(d,E0[4]))],
       41:[add(F[41],scale(t,E0[2]))],
       43:[add(F[43],scale(c,E0[5])),sub(A[43][99],scale(e,E0[5]))]}
    assert all(min(g)>0 for L in B.values()for g in L)
    assert max(dot(g,X)for g in B[40])==36209
    for i in SPECIAL:
        for j,g in enumerate(B[i]):
            H=[sub(b,g)for k,b in enumerate(A[i])if k!=i]
            H.extend(sub(g,b)for b in [F[i]]+B[i]if b!=g)
            yield i,j,g,H
def audit():
    todo={(i,j):(g,H)for i,j,g,H in expanded('.')}
    counts=Counter();mixed=0
    for i,j,T,L,P,D in json.loads(Path('switch.json').read_text()):
        g,H=todo.pop((i,j))
        arcs=[(a,b,d,row(c))for a,b,d,c in T]
        edges=list(map(tuple,L))
        supports=[(h,parse(w))for h,w in P]
        tests=drawing(i,j,g,arcs,edges,supports,None)
        conic(H,tests,D)
        counts[0]+=len(tests)-len(D)
        counts.update(len(v)for k,v in D)
        mixed+=sum(0<t<1 for h,t in supports)
    assert not todo
    print('PASS 5 extra drawings',sum(counts.values()),'signs','sparsity',counts,'mixed',mixed)
if __name__=='__main__':audit()
