"""Printed 21-row table and its finite covering check."""
from show_unsplit import *
@lru_cache(None)
def table():
    lines=(ROOT/'gap-table.dat').read_text(encoding='ascii').splitlines()
    out=[]
    tex=(ROOT/'pm-gap.tex').read_text(encoding='utf8')
    for index,line in enumerate(lines,1):
        tabrow=str(index)+'&'+'&'.join(r'\texttt{'+u+'}'for u in line.split())+r'\\'
        assert tabrow in tex
        d,f,h,s=[tuple(map(int,x))for x in line.split()]
        assert tuple(map(len,(d,f,h,s)))==(8,10,13,13)
        E=set(zip(f[::2],f[1::2]))
        E.update((i,j)for i,j in PAIRS if j-i in(1,7))
        assert len(E)==13 and E<=set(PAIRS)and max(s)<=6
        G0=dict(zip(sorted(E),h))
        g=tuple(G0.get(e,-1)for e in PAIRS)
        assert len(methods(d,g)[1])==13
        out.append((d,g,s))
    assert len(out)==21
    return out

def covered(C,G0,V0):
    d0,h0,x=C
    t,d,h,s=G0
    y=tuple(max(k for k in range(j+1)if s>>k&1)for j in x)
    # Reindex the given target to the new chart.
    for i in range(8):
        for a in (1,-1):
            m=(d0[0]-a*d[i])%8
            if any((m+a*d[(i+a*j)%8])%8!=d0[j]for j in range(8)):continue
            d1,h1=orient(d,h,i,a,m)
            assert d1==d0
            if any((k>=0)!=(l>=0)for k,l in zip(h0,h1)):continue
            if tuple(t[PAIRS.index(ordered_e(i,a,e)[0])]for e,k in zip(PAIRS,h0)if k>=0)!=y:continue
            for e,k,l in zip(PAIRS,h0,h1):
                if k==l:continue
                edge,rev=ordered_e(i,a,e)
                j=(a*(k-m+int(a<0))-rev)%8
                if equality_sets(t,d,h,edge,j,V0)!=V0:break
            else:return True
    return False
def coverage(Y):
    P=table()
    n=0
    for G in Y:
        for k,V0 in G.items():
            assert any(covered(u,k,V0)for u in P)
            n+=1
    assert n==116
    print('The printed 21 rows cover all',n,'template occurrences.',flush=True)
def printed(x):
    d0,K,Q=qval(x)
    out={}
    for j,(d,h,t)in enumerate(table(),1):
        seq,P,M,E0,C=methods(d,h)
        a=tuple(x[k]for k in t)
        L=tuple(dot(y,a)for y in C)
        if min(L)<=0 or sum(L)!=Q:continue
        pos=points(tuple(dot(y,L)for y in M))
        labels=list(range(8));lst=[]
        for u,i,k in sorted((norm(sub(pos[i],pos[k])),i,k)for i,k in PAIRS):
            v,w=labels[i],labels[k]
            if v!=w:
                labels=[v if z==w else z for z in labels]
                lst.append(u)
        if tuple(lst)!=x:continue
        out.setdefault(canonical_set(pos)[0],j)
    i,=[j for j in G if dot(A[j],x)==min(dot(y,x)for y in A)]
    for name,t,d,h,p,L in star_cases(x,d0,Q,i):
        out.setdefault(canonical_set(p)[0],name)
    return out

def samples():
    A0=tuple(map(R,(23,51,64,74,84,84,85)))
    B0=tuple(map(R,(51,109,128,142,175,175,176)))
    C0=tuple(map(R,(67,148,149,207,239,240,241)))
    for x,n,m in ((gap12(),12,8),(gap7(),7,3),(A0,4,4),(B0,4,2),(C0,2,0)):
        L,Q,T0,C=unsplit(x)
        assert len(C)==n and L<Q<T0
        assert sum(name[0]=='N'for name,*_ in C)==m
        V0=printed(x)
        assert len(V0)==n
        distances=set()
        for name,t,d,h,p,ell,g in C:
            y=V0[canonical_set(p)[0]]
            assert (name[0]=='N')==isinstance(y,int)
            assert g==1 and min(ell)>0 and sum(ell)==Q
            seq,arms,*_=methods(d,h)
            loc={():O}
            for k,v in zip(arms,ell):loc[k]=add(loc[k[:-1]],mul(v,V[k[-1]]))
            assert all(loc[k]==q for k,q in zip(seq,p))
            D=tuple(sorted(norm(sub(p[j],p[k]))for j,k in PAIRS))
            distances.add(D)
        if n in (7,12):assert len(distances)==n
        if n==12:
            assert Q-L==(8783*r-12412)/13202
            for j,name in [(5,'A2'),(6,'C2')]:
                t,=[t for a,t,d,h,p,ell,g in C if V0[canonical_set(p)[0]]==j]
                u,=[t for a,t,d,h,p,ell,g in C if a==name]
                assert tuple(t[PAIRS.index(pair((i+6)%8,(k+6)%8))]for i,k in PAIRS)==u
        print('Sets',n,'ordinary',m,'rows',tuple(V0.values()),'L',L,'Q',Q,'T',T0,flush=True)
    for x,n in [(peak23(),23),(peak8(),8)]:
        L,Q,T0,C=unsplit(x)
        assert L==Q<T0 and len(C)==n
    print('PASS. Printed table and examples.',flush=True)

if __name__=='__main__':samples()
