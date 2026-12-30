"""Independent coordinate signatures and exact sample checks."""
from show_ordinary import *
from collections import Counter

def examples():
    cases=[
        ('corner M',peak23(),23,0,(67-3*r)/8,(19+31*r)/8),
        ('strict eight',peak8(),8,0,(1436+1361*r)/398,(1355*r-235)/199),
        ('integer seven',tuple(map(R,(1,4,16,84,338,439,512))),7,0,(2846+1409*r)/4,(1428+701*r)/2),
        ('integer twenty-one',tuple(map(R,(10,11,11,12,12,12,13))),21,0,(435+33*r)/7,(215+43*r)/4),
        ('constant',(o,)*7,1,1,(37+3*r)/7,(9+2*r)/2),
        ('symmetric corner',peak23()[:-1]+(peak23()[-2],),9,1,None,None),
        ('symmetric overlap',(o,)*3+(4-2*r,)*4,5,1,None,None),
    ]
    U=(o,)*3+(4-2*r,)*3+(2*o,)
    V0=(o,)+((23-3*r)/14,)*5+(2*o,)
    for label,x in [('first segment',U),('second segment',V0)]:
        cases.append((label,mul(o/2,add(x,peak23())),23,0,None,None))
    for label,x,n,sym,Q0,T0 in cases:
        Q,T,C=solve(x)
        if Q0!=None:assert(Q,T)==(Q0,T0)
        assert Counter(y[-1]for y in C)==Counter({1:n-sym,2:sym})
        # Compute the canonical signature by anchoring at each point
        # and sorting an unordered list of all pairwise offsets.
        seen=set();energies=set();spectra={}
        for a,d,h,P0,L0,g in C:
            M=[[norm(sub(p,q))for p in P0]for q in P0]
            energies.add(sum(sum(v)*dot(v,v)for v in M))
            spectra.setdefault(tuple(sorted(M[i][j]for i,j in PAIRS)),[]).append(len(seen)+1)
            S=[]
            for p in P0:
                for s in (-1,1):
                    for j in range(8):
                        S.append(tuple(sorted(rotate((u,v*s),j)for y in P0 for u,v in [sub(y,p)])))
            k=min(S)
            assert S.count(k)==g and k not in seen
            seen.add(k)
            seq,arms,*_=methods(d,h)
            y={():O}
            for k,l in zip(arms,L0):y[k]=add(y[k[:-1]],mul(l,V[k[-1]]))
            assert all(y[k]==p for p,k in zip(P0,seq))
            # Kruskal's algorithm checks the exact ordered list independently.
            labels=list(range(8));out=[]
            for v,i,j in sorted((norm(sub(P0[i],P0[j])),i,j)for i,j in PAIRS):
                a,b=labels[i],labels[j]
                if a!=b:
                    labels=[a if t==b else t for t in labels]
                    out.append(v)
            assert tuple(out)==x and sum(L0)==Q and min(L0)>0
        if x==peak23():
            assert len(energies)==23 and [u for u in spectra.values()if len(u)>1]==[[4,12]]
        print(label,n,'classes,',sym,'symmetric, Q',Q,'T',T,flush=True)
    print('PASS. Exact supporting examples.',flush=True)
if __name__=='__main__':examples()
