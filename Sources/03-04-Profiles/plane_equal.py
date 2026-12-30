"""Exact checks for equality below the 96 single rows.

Run python -B -E -S -s plane_equal.py in the unpacked companion package.
No floating arithmetic, optimizer or plane exclusion tree is needed.
"""
from spurs import *
from itertools import permutations

A,G,CASES,B=data()

@lru_cache(None)
def possible():
    cert=json.loads((ROOT/'transport.json').read_text())
    t,c=graph(star)
    Y=traces(c,B)
    assert (len(Y),sum(Y.values()))==(830,1059)
    active=verify_rows(B,Y,False,cert,'base')
    out=histories(c,active)
    assert len(active)==153 and len(out)==162
    assert Counter(p for t,p in out)=={p:Y[p]for p in active}
    print('Histories with strict comparison to single rows',len(out),flush=True)
    return out
def cut8(W,a,b,n):
    if not W:return W
    D={x:dot(a,x)-b for x in W}
    if min(D.values())>=0:return W
    out={x:m|((1<<n)if D[x]==0 else 0)for x,m in W.items()if D[x]>=0}
    good0=[x for x in W if D[x]>0]
    bad0=[x for x in W if D[x]<0]
    for x in good0:
        for y in bad0:
            common=W[x]&W[y]
            if common.bit_count()<7:continue
            if sum(1 for m in W.values()if m&common==common)>2:continue
            v=add(y,mul(-D[y]/(D[x]-D[y]),sub(x,y)))
            assert dot(a,v)==b and v not in out
            out[v]=common|(1<<n)
    return out
def k8(i,F):
    f=suffix(data()[0][i])+(o,)
    W={(z,)*8:255}
    for j,b in enumerate(f):W[(z,)*j+(1/b,)+(z,)*(7-j)]=511^(1<<j)
    B=data()[-1]
    L=[b+(-o,)for b in B]+[g+(z,)for g in F if g not in B]
    for j,g in enumerate(L):W=cut8(W,g,o,9+j)
    return W,len(L)+9
def all8():
    T=possible()
    obj=[];records=set()
    for a,(i,F,J0)in enumerate(jobs()):
        W,last=k8(i,F)
        if a in(3,4):field_face(W,a)
        print('base',a,len(W),'strict',sum(x[-1]>0 for x in W),flush=True)
        J=[]; pool={}
        for tag,f in T:
            if f not in pool:
                ds=[dot(f,x[:7])for x in W]
                if min(ds)>1:pool[f]=[]
                elif min(ds)==1:pool[f]=[x for x,c in zip(W,ds)if c==1]
                else:pool[f]=list(cut8(W,mul(-1,f)+(z,),-o,last))
            U=pool[f]
            if not any(x[-1]>0 for x in U):continue
            J.append((tag,f))
            for x in U:
                b=tuple(sum(x[:j+1],z)for j in range(7))
                H0=tuple(b[int(a)]for a in tag)
                t=1-dot(f,x[:-1])
                assert 1-t==price(H0)
                records.add((H0,t,x[-1]>0,a))
        print('hist',len(J),'orbits',len({s for t,p in J for s in sym(t)}),'total records',len(records),flush=True)
        assert len(J)==(18,54,9,18,54)[a] and len({u for t,p in J for u in sym(t)})==16*len(J)
        obj.append({t for t,p in J})
    assert len(records)==2979
    return records,obj
def zeroS(i):
    f=suffix(A[i]); L=list(B)+[suffix(A[j])for j in G if j!=i]
    # cone over scaled ordered simplex with height <= f
    W={}
    W[(z,)*8]=(1<<9)-1
    for j,m0 in enumerate(f):
        v=(z,)*j+(1/m0,)+(z,)*(6-j)
        for s in (0,1):
            W[v+(s*o,)]=(127^(1<<j))|(1<<(7+s))|(1<<9)
    L8=[b+(-o,)for b in B]+[b+(z,)for b in L if b not in B]
    for j,a in enumerate(L8):W=cut8(W,a,o,10+j)
    V0=[x for x in W if dot(f,x[:7])==1]
    print('Cell',i,'vertex size',len(V0),sum(x[-1]>0 for x in V0),flush=True)
    J0=[];R0=set()
    for t,p in possible():
        vals=[dot(p,v[:7])for v in V0]
        assert min(vals)>=1
        U=[v for v,a in zip(V0,vals)if a==1]
        if not U or max(v[-1]for v in U)==0:continue
        J0.append(t)
        for v in U:
            x=tuple(sum(v[:j+1],z)for j in range(7))
            Z=matrix(x,tuple(map(int,t)))
            R0.add((Z,z,v[-1]>0,{40:1,41:2,43:4}[i]))
    print('Cell',i,'tag size',len(J0),'records',len(R0),flush=True)
    assert len(J0)==54 and len({u for t in J0 for u in sym(t)})==864
    return set(J0),R0
def zerorecords():
    jsets={};records=set()
    for i in (40,41,43):
        J0,Y=zeroS(i)
        jsets[i]=J0
        records.update(Y)
    assert len(records)==671 and set.union(*jsets.values())=={t for t,p in possible()}
    return records,jsets
def eqrows(records):
    M0={};L={}
    for H0,tau,u0,a in records:
        b=(tuple(H0),tau)
        M0[b]=M0.get(b,False)or u0
        L.setdefault(b,set()).add(a)
    rows=[];labels=[]
    for (H0,tau),u0 in M0.items():
        rows.append(center(H0)+H0+(tau,o))
        labels.append((tuple(sorted(L[H0,tau])),u0))
    return rows,labels
class Closed(Tests):
    @lru_cache(None)
    def rate(self,a):
        return min(dot(v,a) for v in dirs()[:15]+[mul(o/3,c)for c in dirs()[15:]])

def fanchecks(Q,base):
    log=Counter()
    c0=f0=0
    for a in range(8):
        for C0 in chains(a):
            c0+=1
            U=omitted(C0)
            for S in fans(C0):
                f0+=1
                for n in range(len(C0)):
                    w=reject(Q,C0,S,n,U)
                    if w=='remaining':w=final_test(C0,S,n,U)
                    log[w]+=1
    print('Closed fan checks',c0,f0,sum(log.values()),log,flush=True)
    assert (c0,f0,sum(log.values()))==(76,801,4089)
    assert log==Counter({'two rays':2872 if base else 2883,'no balance':495,
                         'circuit':382 if base else 371,'nearest terminal':329,2:3,7:8})
def forcechecks(Q,base):
    if base:
        F=json.loads((ROOT/'level-forces.json').read_text(encoding='ascii'))
        root=F['base'];extra=F['extra']
        assert len(root)==39 and set(extra)=={'1','2','4'}
    else:
        root=json.loads((ROOT/'gateforces3.json').read_text(encoding='ascii'))
        assert len(root)==36
    allT=gen()
    left=set(range(132))-{38}
    for row in root:
        v=witness(row);assert len(v)==14 and Q.check(v,ZERO,True,o)
        left={j for j in left if not good(v,allT[j])}
    print('Common strict topology rows',len(root),'remaining',sorted(left),flush=True)
    if not base:assert not left;return
    assert left=={30,92}
    for k in(1,2,4):
        assert len(extra[str(k)])==2
        for j,row in zip(sorted(left),extra[str(k)]):
            v=witness(row)
            assert len(v)==14 and good(v,allT[j])
            a=clear(v+ZERO+(z,-o))
            nz=[(i,s,t)for i,(s,t)in enumerate(a)if s or t]
            for x,(cl,strict) in zip(Q.rows,Q.labels):
                if k in cl: assert eval_min(nz,x)>=int(strict)

def center_tests(rows,labels,base):
    assert all(dot(sub(F1,F0),v)==0 for v in zip(*P))
    assert all(dot(force_row(t0),v)==1 for v in zip(*P))
    assert all(tuple(dot(a,v)for v in zip(*C))==unit(i,13) for i,a in enumerate(tuple(tuple(dot(row,v)for v in zip(*P))for row in D)))
    if base:return
    cs=tuple(max(3+r,max(dot(proj(1,3,j),v)for v in dirs()))for j in range(8))
    assert cs[2]==3+r==1/((3-r)/7)
    for row,(L,positive) in zip(rows,labels):
        p,hh,tau=row[:14],row[14:-2],row[-2]
        assert hh[PAIRS.index((1,3))]>=0
        assert center(hh)==p and dot(force_row(t0),p)==price(hh)==1-tau
        assert tau>=0
        b=lengths(p)
        assert position(b)==p and sum(b)==1-tau and min(b)>=0
        # The 1-3 projections at the center, for every direction.
        for j,c0 in enumerate(cs):
            v=hh[PAIRS.index((1,3))]-dot(proj(1,3,j),p)-c0*tau
            if j!=2:assert v>=0  # heading 2 follows from the history comparisons when W < cap
    print('Chord requirements',cs, 'except 2, obtained directly from Z_2 by profiles_equal',flush=True)

def chamberchecks(records,base):
    rows,labels=eqrows(records)
    print('Distinct closed records',len(rows),'strict',sum(s for L,s in labels),flush=True)
    assert (len(rows),sum(s for L,s in labels))==((669,301)if base else(2404,1041))
    Q=Closed(rows,labels)
    for e,j in h.items():
        for k in((j-1)%8,(j+1)%8):
            assert Q.check(sub(proj(*e,j),proj(*e,k)))
    assert Q.check(force_row(t0))
    for s in range(3):
        for k in range(4):
            if (s,k)==(0,0):continue
            a=sub(force0(s,k,1-q),force0(s,k,2*q))
            assert Q.check(a)or Q.check(mul(-1,a))
    for i,j in PAIRS:
        if (i,j)in E or (i,j)==(1,3):continue
        found=set()
        for k in range(8):
            found.update(Q.per_cell(proj(i,j,k),mul(-1,demand(i,j))))
        assert len(found)==5
    for k in range(8):
        u0=Q.per_cell(mul(-1,proj(1,3,k)),demand(1,3))
        if k not in(2,3):assert len(u0)==5
        if k==3:assert {0,1,2}<=u0
    # The two directions maximizing the available chord headings.
    for k,c0,a0 in((2,(3-r)/7,2),(3,(2+3*r)/28,1)):
        rates=[dot(proj(1,3,k),v)for v in dirs()[:15]]
        assert max(rates)==1/c0 and [j for j,c1 in enumerate(rates)if c1==max(rates)]==[a0]
    for row,(_,strict)in zip(rows,labels):
        for v in ((z,)*14,dirs()[1],dirs()[2],dirs()[7]):
            p=add(row[:14],mul(row[-2],v))
            ell=lengths(p)
            assert position(ell)==p
            assert min(ell)>=0 and (not strict or min(ell)>0)
    print('All heading, sign and arm tests passed.',flush=True)
    center_tests(rows,labels,base)
    forcechecks(Q,base)
    fanchecks(Q,base)
def aval(t,b,j):
    h0=matrix(b,t)
    w=price(h0);v=center(h0)
    s=(3-r)/7 if j==2 else (2+3*r)/28
    return w+s*(h0[PAIRS.index((1,3))]-dot(proj(1,3,j),v))
def altmain(i):
    word={40:'256',41:'25634',43:'25346'}[i]
    k=len(word)
    def rank(a,b):
        a,b=map(str,(a,b))
        if i==40 and (a in '34'or b in '34'):return 6 if '4'in (a,b)else 5
        if '0' in(a,b):return k+1
        if a=='1'and b=='7':return k-1
        if a in '17'or b in '17':return k
        return max(word.index(a),word.index(b))-1
    return tuple(rank(*e)for e in PAIRS)
def altreal(i):
    if i!=41:return alternate(i)
    word='25634'
    def rank(a,b):
        a,b=map(str,(a,b))
        if a=='1'and b=='7':return 4
        if a in '017'and b in '017':return 5
        if a in '017'or b in '017':return 6
        return max(word.index(a),word.index(b))-1
    return tuple(rank(*e)for e in PAIRS)
def target(i):
    return {'A':canonical(i),'B':altmain(i),'C':altreal(i)}
U0=[(z,)*j+(o,)*(7-j)for j in range(7)]
@lru_cache(None)
def terms(t):
    return tuple(tuple(fn(b)for b in U0)for fn in (lambda b:price(matrix(b,t)),lambda b:aval(t,b,2),lambda b:aval(t,b,3)))
def points_at(i,t,j,arm,ref):
    W,Z2,Z3=terms(t);Z=Z2 if j==2 else Z3
    Y,Z2p,Z3p=terms(ref);U=Z2p if j==2 else Z3p
    row=W if arm==0 else Z
    demand0=Y if arm==0 else U
    matches=set(target(i))
    for k in range(7):
        if row[k]!=demand0[k]:continue
        H0=matrix(U0[k],t)
        matches={name for name in matches if H0==matrix(U0[k],target(i)[name])}
    return ''.join(sorted(matches))

def profiles_equal(obj,jsets):
    assert all(min(v)>0 for v in A+[a for i in G for a in G[i]]+[a for i in G for a in CASES[i]])
    assert obj[0]<=obj[1]and obj[3]<=obj[4]
    c=(8-5*r)/7;e=(4*r-5)/7;g=(15-9*r)/14
    for a,i in enumerate((40,41,43)):
        k=3 if i==40 else 5
        y0=unit(k,7);y1=unit(k+1,7)
        T0=target(i)
        W=suffix(A[i]);Z2=suffix(G[i][1]);Z3=suffix(G[i][0])
        assert terms(T0['A'])==(W,Z2,Z3)
        w=add(W,mul(c,y0));a0=sub(Z2,mul(e,y0));b0=add(Z3,mul(g,y0))
        assert terms(T0['B'])==(w,a0,b0)
        if i==40:
            a0=sub(a0,mul((3-r)/7,y1))
            b0=sub(b0,mul((2+3*r)/28,y1))
        assert terms(T0['C'])==(w,a0,b0)
        if i!=41:assert (w,a0)==tuple(map(suffix,CASES[i]))
        for name,name2,index in [('A','B',k),('B','C',k+1)]:
            assert all((matrix(u,T0[name])!=matrix(u,T0[name2]))==(t==index)
                       for t,u in enumerate(U0))
        for t,u in enumerate(U0):
            if t not in(k,k+1):assert matrix(u,T0['A'])==matrix(u,T0['C'])
        # W distinguishes A from C if alpha is positive.
        C0=Counter()
        for tag in jsets[i]:
            t=tuple(map(int,tag))
            assert bigger(terms(t)[0],W)
            h0=points_at(i,t,2,0,T0['A'])
            assert h0
            C0[h0]+=1
        assert C0==Counter({'ABC':30,'C':9,'A':9,'AB':6})
        C1=Counter()
        relevant=obj[(1,2,4)[a]]
        assert relevant<=jsets[i]
        for tag in relevant:
            t=tuple(map(int,tag));v=terms(t)
            for j in ((2,3)if i==43 else(2,)):
                ref=['A','C']if i!=41 and j==2 else ['A']
                def fits(n):return all(bigger(v[l],terms(T0[n])[l])for l in(0,j-1))
                n=next(n for n in ref if fits(n))
                for arm in ([1]if n=='A'else [0,1]):
                    assert points_at(i,t,j,arm,T0[n])
                C1[j,n]+=1
        assert C1==[{(2,'A'):39,(2,'C'):15},{(2,'A'):9},{(2,'A'):45,(2,'C'):9,(3,'A'):54}][a]
        print('Cell',i,'assignments at L=Q',sorted(C0.items()),'references at L<Q',sorted(C1.items()),flush=True)

E0=frozenset(E)
J=E0|{(1,3)}
Gs={'base':E0,'aug':J,'minus12':J-{(1,2)},'minus23':J-{(2,3)}}
def degree(G):return [sum(i in e for e in G)for i in range(8)]
def maps(G,F):
    a,b=degree(G),degree(F)
    for p in permutations(range(8)):
        if all(a[i]==b[j]for i,j in enumerate(p)) and frozenset(pair(p[i],p[j])for i,j in G)==F:
            yield p
def valid(p,G,L):
    for k in range(8):
        for s in (1,-1):
            if all((s*h[e]+k-int(s<0))%8==heading(p[e[1]],p[e[0]])for e in G if e in h and pair(p[e[0]],p[e[1]])in h):
                yield (k,s)

def isometry_test():
    all0=all1=0
    for i,G0 in Gs.items():
        for j,L0 in Gs.items():
            T0=list(maps(G0,L0));all0+=len(T0)
            for p in T0:
                for k,s in valid(p,G0,L0):
                    assert i==j and p==tuple(range(8))and (k,s)==(0,1)
                    all1+=1
    print('Undirected isomorphisms',all0,'compatible',all1,flush=True)
    assert (all0,all1)==(8,4)
def qval(x):
    y=tuple(a-b for a,b in zip(x,(z,)+x[:-1]))
    base=min(dot(b,y)for b in B)
    price0=min([base]+[max(dot(a,y),dot(b,y))for a,b in targets(A,G,CASES)])
    return y,base,price0

def allsolutions(x):
    assert len(x)==7 and x[0]>0 and all(i<=j for i,j in zip(x,x[1:]))
    y,K,Q=qval(x)
    assert Q<K,'This theorem requires Q strictly below all 96 singles.'
    L=min(dot(g,x)for g in A)
    i,=[i for i in G if dot(A[i],x)==L]
    ret={}
    for n,t in target(i).items():
        h0=matrix(x,t);W=price(h0)
        if W>Q:continue
        for j in ((2,3)if i==43 else(2,)):
            zz=aval(t,x,j)
            if zz>Q:continue
            assert max(zz,W)==Q
            p=add(center(h0),mul(Q-W,dirs()[2 if j==2 else 1]))
            r0=lengths(p)
            assert min(r0)>0 and sum(r0)==Q and position(r0)==p
            P0=points(p)
            mat=[[norm(sub(a,b))for a in P0]for b in P0]
            for k in range(8):
                for a in range(8):
                    for b in range(8):mat[a][b]=min(mat[a][b],max(mat[a][k],mat[b][k]))
            assert tuple(mat[a][b]for a,b in PAIRS)==h0
            ret.setdefault(p,n+str(j))
    return i,L,Q,K,ret

def field_face(W,a):
    # On the 43 arm a, the maximum arm and g0 cannot tie
    # at height 1 over a field not containing sqrt(2).
    T=CASES[43][a-3];U=G[43][0]
    coef=[R(3*g.a+5*g.b,0,g.d)for g in mul(28,sub(U,T))]
    assert coef==([-23,7,0,-1,1,0,0]if a==3 else [-5,27,0,-3,-17,0,0])
    n=0
    for v in W:
        x=tuple(sum(v[:j+1],z)for j in range(7))
        if dot(T,x)==dot(U,x)==1:
            n+=1
            assert dot(coef,x)<=0 and (v[-1]==0 or dot(coef,x)<0)
    assert n==(31 if a==3 else 27)

def local_rates():
    V0=dirs()[:15]
    assert max(diam(v)for v in V0)==diam(V0[7])==16+12*r
    for j,k in((2,2),(3,1)):
        w=[dot(proj(1,3,j),v)for v in V0]
        kept=[(diam(v),i,-1)for i,v in enumerate(V0)if w[i]>=0]
        def edge(a,b):
            return add(V0[a],mul(w[a]/(w[a]-w[b]),sub(V0[b],V0[a])))
        cut=[(diam(edge(a,b)),a,b)for a,x in enumerate(w)for b,y in enumerate(w)if x>0 and y<0]
        ext=[(diam(edge(k,b)),k,b)for b in range(15)if b!=k]+[(diam(V0[k]),k,-1)]
        assert len(kept)+len(cut)==(31 if j==2 else 64)
        assert max(kept+cut)==((3+2*r,2,7)if j==2 else ((26+24*r)/7,1,7))
        assert max(ext)==((4+5*r,2,1)if j==2 else ((26+24*r)/7,1,7))
        print('Chord',j,'truncated vertices',len(kept)+len(cut),'sharp',max(kept+cut),'stretched',max(ext))
    for i in G:
        for t in target(i).values():
            assert {t[PAIRS.index(e)]for e in E if e not in((1,2),(2,3),(5,6))}==set(range(7))

SAMPLES=[
    tuple(map(R,(21,41,52,53,58,72,73))),
    tuple(map(R,(67,148,149,207,239,240,241))),
    (R(21),R(41),R(52),R(134,-21,2),R(58),R(72),R(73)),
    (R(6),R(13),R(14),R(18),R(906,581,82),R(977,531,82),R(22)),
    tuple(map(R,(6,13,14,18,21,21,22)))
]
def exampletests():
    words=[['A2'],['B2','C2'],['A2','B2','C2'],['A2','A3','B2','C2'],['A2','C2']]
    for j,(x,expected)in enumerate(zip(SAMPLES,words)):
        i,L,Q,K,U=allsolutions(x)
        assert list(U.values())==expected
        if j<4:assert L<Q<K and all(a<b for a,b in zip(x,x[1:]))
        else:assert L==Q<K
        print('Cell',i,'sample',x,'L',L,'Q',Q,'single min',K,'solutions',expected,flush=True)

def arithmetic():
    c=(8-5*r)/7
    assert mul(2/c,sub(G[40][1],CASES[40][0]))==(-1-r,-1,1,-2,0,2,0)
    assert mul(2/c,sub(G[43][1],CASES[43][0]))==(-1-r,-r,0,-1,1,r,0)
    assert mul(28,sub(G[43][0],G[43][1]))==(-r,-16+15*r,0,14-9*r,16-9*r,-10+2*r,0)
    a,b=[sub(g,CASES[43][0])for g in G[43]]
    assert a[0]*b[1]-a[1]*b[0]==(69-44*r)/196
    assert t0==(19*r-22)/7 and 1-q<t0<2*q and min(m.values())>0
    assert force_row(t0)==add(*(mul(m[e],x)for e,x in zip(E,D)))
    assert len(gen())==len(set(gen()))==132
    assert T==((1,1),(2,2),(3,3),(4,4),(3,4),(5,5),(3,5),(2,5),(6,6),(2,6),(7,7),(2,7),(1,7))
    for t in (1-q,2*q,t0):
        assert good(force_row(t),T) and add(*(force(j,t)for j in d))==O
        for (i,j),k in zip(T,K,strict=True):
            v=add(*(force(d[a],t)for a in range(i,j+1)))
            assert v==force(k,t)and dual(v)==1
            if t==t0:assert {a for a in range(8)if dot(v,V[a])==1}=={k}
    assert K==tuple(map(int,'6447607607207'))
    assert d==tuple(map(int,'36447002'))or list(d)==list(map(int,'36447002'))
    assert list(h.values())==[2,3,1,3,6,4,3,5,4,7,6,5,3]
    assert E==[(0,1),(1,2),(2,3),(3,4),(4,5),(3,5),(2,5),(5,6),(2,6),(6,7),(2,7),(1,7),(0,7)]
    a,b=redundant(A,G,CASES)
    assert a==terms(altmain(41))[0]and b==terms(altmain(41))[1]
    print('Arithmetic and force identities passed.',flush=True)

def main():
    arithmetic()
    local_rates()
    exampletests()
    isometry_test()
    records,obj=all8()
    zero,jsets=zerorecords()
    profiles_equal(obj,jsets)
    chamberchecks(records,False)
    chamberchecks(zero,True)
    print('PASS. Equality below the single rows.')
    return records,obj
if __name__=='__main__':main()
