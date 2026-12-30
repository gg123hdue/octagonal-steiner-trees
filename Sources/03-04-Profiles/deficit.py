"""The exact shortage function on the half-open cost interval [L,Q)."""
from plane_equal import *
CHARTS={40:(('A',1),('A',2),('C',1),('C',2)),
        41:(('A',2),('A',3)),
        43:(('A',2),('A',3),('C',2))}
RATES={1:3*r-4,2:(3-r)/7,3:(2+3*r)/28}
@lru_cache(None)
def cuts(t,j):
    if j>1:return terms(t)[j-1]
    def value(b):
        h0=matrix(b,t)
        return price(h0)+RATES[1]*(h0[PAIRS.index((1,3))]-dot(proj(1,3,1),center(h0)))
    return tuple(value(b)for b in U0)
def idx(j):return 1 if j==3 else 2
def force_label(i,t,j,ref):
    res=set(target(i))
    for l,(a,b)in enumerate(zip(cuts(t,j),cuts(ref,j))):
        assert a>=b
        if a==b:
            res={n for n in res if matrix(U0[l],t)==matrix(U0[l],target(i)[n])}
    return ''.join(sorted(res))
def basic_checks(records,obj):
    rows,flags=eqrows(records)
    Q=Closed(rows,flags)
    X=sub(unit(4,14),unit(0,14)) # X3-X1
    Y=sub(unit(1,14),unit(5,14)) # Y1-Y3
    assert {0,1}<=Q.per_cell(sub(Y,X),ZERO)&Q.per_cell(add(X,Y),ZERO)
    assert {2,3,4}<=Q.per_cell(X,ZERO)&Q.per_cell(Y,ZERO)
    vertices=dirs()[:15]+[mul(o/3,c) for c in dirs()[15:]]
    for j,a in RATES.items():
        vv=[dot(proj(1,3,j),v) for v in vertices]
        assert max(vv)==1/a and [k for k,v in enumerate(vv)if v==max(vv)]==[idx(j)]
        print('Projection',j,'max',max(vv),'at',E[idx(j)])
    for a,i in enumerate((40,41,43)):
        T0=target(i)
        for n,t in T0.items():
            g=[[100]*8 for _ in range(8)]
            for e in E:
                if e not in ((1,2),(2,3)):
                    k,l=e
                    g[k][l]=g[l][k]=t[PAIRS.index(e)]
            for l in range(8):
                g=[[min(g[b][c],max(g[b][l],g[l][c])) for c in range(8)]for b in range(8)]
            assert tuple(g[b][c]for b,c in PAIRS)==t
        for j in sorted({j for n,j in CHARTS[i]}):
            count=Counter()
            for tag in sorted(obj[(1,2,4)[a]]):
                t=tuple(map(int,tag))
                def fits(u):return bigger(terms(t)[0],terms(u)[0]) and bigger(cuts(t,j),cuts(u,j))
                n=next(n for n,k in CHARTS[i] if j==k and fits(T0[n]))
                label=force_label(i,t,j,T0[n])
                assert label
                count[n,label]+=1
            d0=Counter()
            for (n,name),v in count.items():d0[n]+=v
            assert d0=={(40,1):{'A':39,'C':15},(40,2):{'A':39,'C':15},
                        (41,2):{'A':9},(41,3):{'A':9},
                        (43,2):{'A':45,'C':9},(43,3):{'A':54}}[i,j]
            print('cell and heading',i,j,sorted(count.items()),flush=True)

def prices(x):
    t=sub(x,(z,)+x[:-1])
    F=[dot(row,x)for row in A]
    L=min(F)
    P=max([L]+[min(F[:i]+F[i+1:]+[dot(a,x)for a in G[i]])for i in G])
    Q=min([dot(row,t)for row in B]+[max(dot(row,t),dot(g,t))for row,g in targets(A,G,CASES)])
    return F.index(L),L,P,Q
def yz(i,x,n,j):
    w=target(i)[n]
    t=sub(x,(z,)+x[:-1])
    return dot(terms(w)[0],t),dot(cuts(w,j),t)
def gap(i,x,n,j,s):
    return (yz(i,x,n,j)[1]-s)/RATES[j]
def at(i,x,n,j,s):
    b=matrix(x,target(i)[n]);L=price(b)
    p=add(center(b),mul(s-L,dirs()[idx(j)]))
    assert s>=L
    ell=lengths(p)
    assert min(ell)>0 and sum(ell)==s and position(ell)==p
    assert b[PAIRS.index((1,3))]-dot(proj(1,3,j),p)==gap(i,x,n,j,s)
    return b,p
def winners(i,x,s):
    d0=100000000*max(x)
    C=[]
    for n in sorted(target(i)):
        for j in ((1,2)if i==40 else (2,3)):
            if yz(i,x,n,j)[0]>s:continue
            v=gap(i,x,n,j,s)
            if v<d0:C=[];d0=v
            if v==d0:C.append((n,j))
    assert C
    return C,{at(i,x,n,j,s)for n,j in C}
def cross(i,x,one,two):
    n,j=one
    k,l=two
    s=(gap(i,x,n,j,z)-gap(i,x,k,l,z))/(1/RATES[j]-1/RATES[l])
    assert gap(i,x,n,j,s)==gap(i,x,k,l,s)
    return s
def identities():
    l,q1=(z,)*3+(o,)+(z,)*3,(z,)*4+(o,z,z)
    t0=target(40)
    h=cuts(t0['A'],1)
    assert h==mul(o/2,(-87+70*r,-42+37*r,-35+31*r,-22+21*r,4+r,2+r,2*o))
    assert cuts(t0['B'],1)==add(h,mul(4-3*r,l))
    assert cuts(t0['C'],1)==add(cuts(t0['B'],1),mul(7*r-10,q1))
    assert (3*r-4)==RATES[1] and 10-7*r==q*RATES[1]
    assert (4*r-5)/7==q*RATES[2]
    for i in G:
        T0=target(i)
        k=3 if i==40 else 5
        for j in (2,3):
            coeff=-q*RATES[2]if j==2 else (15-9*r)/14
            assert cuts(T0['B'],j)==add(cuts(T0['A'],j),mul(coeff,unit(k,7)))
            assert cuts(T0['C'],j)==add(cuts(T0['B'],j),mul(-RATES[j]if i==40 else z,unit(k+1,7)))
        for j in (2,3):assert terms(T0['B'])[0]==terms(T0['C'])[0]==add(terms(T0['A'])[0],mul((8-5*r)/7,unit(k,7)))
    print('PASS exact changes under the three mergers.')
Y=(12+4*r,30-r,38-r,38-r,38-r,57-2*r,57-2*r)
F40=(1067,2536,3041,3045,3048,5151,5854)
F43=(3207,8044,9855,11969,13505,13506,14315)

def switches():
    for i,x in [(40,F40),(43,F43)]:
        x=tuple(map(R,x))
        k,L,_,Q=prices(x)
        assert k==i and min(sub(x,(z,)+x[:-1]))>0
        b=dot(CASES[i][0],x)
        n,t=(('A',1),('A',2)) if i==40 else (('A',2),('A',3))
        u,v=(('C',1),('C',2)) if i==40 else (('C',2),('A',3))
        T=cross(i,x,n,t)
        U=cross(i,x,u,v)
        assert L<T<b<U<Q
        P0=[L,T,b,U,Q]
        assert gap(i,x,*t,b)>gap(i,x,*u,b)
        expected={40:(10691+6851*r,6587+9753*r,(74869+47937*r)/7,6589+9753*r,(53994+19469*r)/4),
                  43:((474735+297105*r)/14,(70189+40768*r)/2,(474751+297095*r)/14,(70195+40772*r)/2,(169414+61021*r)/4)}
        assert tuple(P0)==expected[i] and gap(i,x,*v,Q)>0
        print(i,'breaks',P0,'jump',gap(i,x,*t,b)-gap(i,x,*u,b),'end limit',gap(i,x,*v,Q))
        for a,d0 in enumerate((n,t,u,v)):
            s=(P0[a]+P0[a+1])/2
            assert [d for d in winners(i,x,s)[0]if d in CHARTS[i]]==[d0]
        for s in (T,U):
            print('switch at',s,'winners',winners(i,x,s)[0],len(winners(i,x,s)[1]))
        assert tuple(len(winners(i,x,s)[1])for s in (T,U))==((1,1)if i==40 else(2,3))
    for i0,x0,wt,num in (
          (41,(165,360,386,396,517,548,695),(2954+1659*r)/2,2),
          (43,(54,135,163,199,226,226,257),(1205+682*r)/2,4)):
        x=tuple(map(R,x0))
        i,L,_,Q=prices(x)
        s=cross(i0,x,('A',2),('A',3))
        assert i==i0 and L<s<Q and s==wt
        assert len(winners(i0,x,s)[1])==num
        print('internal switch',i0,x,'at',s,num,'records')
    for y0,E0 in (
          ((2,5,6,6,7,9,9),((275+179*r)/14,25+9*r,(275+179*r)/14)),
          ((9,18,22,22,25,36,36),((145+101*r)/2,(464+79*r)/4,(1271+526*r)/14)),
          ((35,97,100,101,126,133,134),((4428+3025*r)/14,(1871+436*r)/4,(8802+6089*r)/28))):
        xx=tuple(R(t)for t in y0)
        assert prices(xx)[1:]==E0 and E0[-1]<E0[-2]
    print('PASS arithmetic of the four-piece examples, multiple records and P>Q.')

RAYS={40:(o,(2+3*r)/2,3+r,2+2*r,2+2*r,(18+9*r)/4,(18+9*r)/4),
      41:(o,(-4+7*r)/2,(2+3*r)/2,(2+3*r)/2,-3+5*r,(-4+9*r)/2,(-4+9*r)/2),
      43:(o,(39+35*r)/8,(39+35*r)/8,(25+21*r)/4,(33+23*r)/4,(33+27*r)/4,(33+27*r)/4)}
sets={40:('5d','7d','48','67','84','1h','2h'),41:('4d','7d','37','47','51','73','2h'),43:('3d','7d','49','50','73','2h','3h')}
def bound(i,x):
    n,L,P,Q=prices(x)
    assert L==Q==dot(A[i],x)
    S=[j for a,j in CHARTS[i]if a=='A']
    t=sub(x,(z,)+x[:-1])
    G0=min(gap(i,x,'A',j,L)for j in S)
    f=suffix(A[i]);Z=t+(G0,)
    def row(v):
        if v.endswith('d'):return unit(int(v[:-1])-1,8)
        if v.endswith('h'):
            j=int(v[:-1])
            h=mul(1/RATES[j],sub(cuts(target(i)['A'],j),f))
            return h+(-o,)
        return sub(suffix(A[int(v)]),f)+(z,)
    U=(f,(o,)*6+(z,),tuple(R(j)for j in range(7,0,-1)))
    M0=[row(a)for a in sets[i]]
    assert all(dot(t0,Z)==0 for t0 in M0)
    m0=inv([a[1:]for a in M0])
    assert len(M0)==7 and all(tuple(dot(a,b)for a in zip(*m0))==unit(j,7)for j,b in enumerate([t[1:]for t in M0]))
    null={40:[0,1],41:[0,1],43:[1]}
    for j,v in enumerate(U):
        c=G0/dot(v,t)
        target0=mul(c,v)+(-o,)
        p=tuple(dot(target0[1:],a)for a in zip(*m0))
        assert add(*(mul(e,f0)for e,f0 in zip(p,M0)))==target0
        assert min(p)>=0 and [k for k,b in enumerate(p)if b==0]==(null[i] if j==1 else [])
    assert all(raw[6]>=1 for raw in A)
    assert yz(i,x,'A',2)[0]==L
    H0=matrix(x,target(i)['A'])
    assert H0[PAIRS.index((1,3))]==x[5]
    if i==43:assert all(row[6]==0 for k,row in enumerate(M0)if k!=1)
    out=(G0,)+tuple(G0/dot(v,t)for v in U)
    print('limiting data',i,out)
    return out
def sharp():
    k40,k41,k43=[bound(i,x)for i,x in RAYS.items()]
    assert k40==(3-r,(720*r-1012)/113,(16-10*r)/9,(76-51*r)/82)
    assert k41==((19-13*r)/2,(1051*r-1460)/1687,(119*r-158)/146,(623*r-838)/3218)
    assert k43==((7+16*r)/8,(10124-6293*r)/25153,(211-113*r)/246,(3087-1741*r)/14978)
    assert k40[1]>k43[1]>k41[1]>0 and 2-r>k43[2]>k40[2]>k41[2]>0
    assert k40[3]>k43[3]>k41[3]>0
    for i,x0 in [(40,F40),(43,F43)]:
        x=tuple(R(v)for v in x0)
        assert min(sub(x,(z,)+x[:-1]))>0 and dot(A[i],x)<prices(x)[3]
        base=RAYS[i]
        for y0 in (base,x):
            assert min(dot(t,y0)for k,t in enumerate(A)if k!=i)>=dot(A[i],y0)
            assert min(dot(v,y0)for v in G[i])>=dot(A[i],y0)
            assert dot(CASES[i][0],y0)>dot(A[i],y0)
    print('PASS all nine dual identities for the limiting constants.')

def allrefs(i):
    T0=target(i)
    if i==40:
        for n in ('A','B','C'):
            v=T0[n]
            h0={e:k for e,k in zip(PAIRS,v)}
            def swap(a):return 7-a if a in(3,4)else a
            T0[n+'+']=tuple(h0[pair(swap(a),swap(b))]for a,b in PAIRS)
    if i==43:
        w='25346170'
        T0['D']=tuple(max(w.index(str(a)),w.index(str(b)))-1 for a,b in PAIRS)
    return T0
JOINT={40:CHARTS[40]+(('A+',1),('C+',1)),41:CHARTS[41],
       43:CHARTS[43]+(('B',2),('C',3),('D',2),('D',3))}
def mark(t):return t[PAIRS.index((1,3))]
def joint_terms(t,j):
    k=mark(t)
    return terms(t)[0],cuts(t,j),k
def match(t,v,j):
    # y is ordered, nonnegative and <= x.
    f,g,k=joint_terms(t,j)
    a,b,l=joint_terms(v,j)
    return k>=l and bigger(f,a) and bigger(sub(g,b),mul(RATES[j],tuple(o*int(l<m<=k)for m in range(7))))
def strip(f):return sub(f,f[1:]+(z,))
def check15(obj):
    import price_tables as tab
    assert [tails for tails in map(suffix,tab.SINGLES)]==B
    assert [tuple(map(suffix,p))for p in tab.plane_rows()[96:]]==list(targets(A,G,CASES))
    for a,i in enumerate((40,41,43)):
        R=allrefs(i)
        for n,j in JOINT[i]:
            w,g,k=joint_terms(R[n],j)
            w0,z0,k0=tab.raw(i,n,j)
            assert w==suffix(w0) and g==suffix(z0) and k+1==k0
            v=sub(strip(g),mul(RATES[j],unit(k,7)))
            assert min(strip(w))>0 and (min(v)>0 or (i,n,j,min(v))==(43,'D',3,0))
        for j in sorted({j for n,j in JOINT[i]}):
            C0=Counter()
            for tag in obj[(1,2,4)[a]]:
                t=tuple(map(int,tag))
                n=next(n for n,r0 in JOINT[i]if j==r0 and match(t,R[n],j))
                equality_words(i,t,j,R[n])
                C0[n]+=1
            assert C0=={(40,1):{'A':26,'A+':13,'C':10,'C+':5},
                        (40,2):{'A':39,'C':15},(41,2):{'A':9},(41,3):{'A':9},
                        (43,2):{'A':30,'C':12,'D':9,'B':3},(43,3):{'A':36,'C':9,'D':9}}[i,j]
            print('two lists',i,j,sorted(C0.items()))
    print('PASS all term identities and dominance by 15 pairs.')

def pressure(t,j):
    # The suffix vector of the second arm after removing its y term.
    return sub(cuts(t,j),mul(RATES[j],tuple(o*int(m<=mark(t))for m in range(7))))
def equality_words(i,t,j,v):
    T=allrefs(i)
    if i==41:T={'A':T['A']}
    for a,b in [(terms(t)[0],terms(v)[0]),(pressure(t,j),pressure(v,j))]:
        assert bigger(a,b)
        I=[k for k in range(7)if a[k]==b[k]]
        assert any(all(matrix(U0[k],t)==matrix(U0[k],w)for k in I)for w in T.values())
        if a==pressure(t,j) and b==pressure(v,j):
            assert all(matrix(U0[k],t)==matrix(U0[k],v)for k in I)
def testplus():
    t=allrefs(40)
    for a in ('A','B','C'):
        assert mark(t[a])==5 and mark(t[a+'+'])==6
        assert sub(terms(t[a+'+'])[0],terms(t[a])[0])==mul((8*r-10)/7,unit(6,7))
        for j,z0 in enumerate((2-r,r),1):
            assert sub(cuts(t[a+'+'],j),cuts(t[a],j))==mul(RATES[j]*z0,unit(6,7))
    for i,k,S in ((40,3,'AB'),(40,4,'BC'),(40,6,['A','A+']),(40,6,['B','B+']),
                  (40,6,['C','C+']),(43,5,'AB'),(43,5,'AD'),(43,6,'BC')):
        T=allrefs(i)
        assert [l for l in range(7)if matrix(U0[l],T[S[0]])!=matrix(U0[l],T[S[1]])]==[k]

def joint_examples():
    from price_tables import joint_rows,interior
    for i,x0 in ((40,F40[:6]+(5152,)),(43,F43)):
        x=tuple(map(R,x0))
        i0,L,_,Q=prices(x)
        assert i==i0
        s=dot(CASES[40][0],x) if i==40 else cross(i,x,('A',3),('C',2))
        assert L<s<Q
        y=tuple(map(R,range(1,6 if i==40 else 5)))
        if i==40:y+=(434+2892*r,(-46063+54965*r)/7)
        if i==43:y+=(19321-4410*r,19321-4408*r,20130-4408*r)
        assert interior(y)and min(sub(x,y))>0
        b=min(max(dot(row,x+y)for row in m)for m in joint_rows())
        assert s==b
        T=allrefs(i);W=set()
        for n,t in T.items():
            H0=matrix(x,t);w=price(H0)
            if w>s:continue
            for j in ((1,2)if i==40 else(2,3)):
                p=add(center(H0),mul(s-w,dirs()[idx(j)]))
                if dot(proj(1,3,j),p)>=y[mark(t)]:
                    W.add(n)
                    assert min(lengths(p))>0 and sum(lengths(p))==s
        assert W==({'A','B','C','A+'}if i==40 else{'A','B','C','D'})
        assert len({matrix(x,T[n])for n in W})==4
        print('joint distinct records',i,sorted(W),'cost',s)

def relative_examples():
    from price_tables import interior
    def val(x,n,j,s):
        k=mark(allrefs(43)[n])
        return gap(43,x,n,j,s)/x[k]
    x=tuple(map(R,(9415,27669,33077,43395,47807,47808,47820)))
    i,L,P,Q=prices(x)
    assert i==43 and interior(x)
    assert L==(1647393+1015404*r)/14 and Q==(568954+220679*r)/4==dot(A[49],x)
    t=(242267+140161*r)/2
    b=dot(CASES[i][0],x)
    u0=t+9+5*r
    v0=(833107+501133*r)/7
    assert b==L+(8-5*r)/7 and L<t<b<u0<v0<Q
    J=[('A',2),('A',3),('C',2),('C',3),('A',3)]
    for a,s in enumerate((t,b,u0,v0)):
        cost=val(x,*J[a],s)-val(x,*J[a+1],s)
        assert cost>0 if a==1 else cost==0
    assert val(x,'A',3,Q)==(242133-169166*r)/47808>0
    print('PASS relative five intervals on strict integer input.')
    x=tuple(map(R,(207,503,567,742,840,841,870)))
    s=(4223+2553*r)/2
    i,L,_,Q=prices(x)
    assert (i,L,Q)==(43,(28477+18636*r)/14,(10318+3783*r)/4)
    assert L<dot(CASES[i][0],x)<s<Q and interior(x)
    assert all(val(x,n,j,s)==(9*r-12)/29 for n,j in J[1:4])
    assert len({at(i,x,n,j,s) for n,j in J[1:4]})==3
    print('PASS relative triple on strict integer input.')

def sectors(obj):
    # Directly group the 162 words by suffixes and bound the two angles.
    X=sub(unit(4,14),unit(0,14))
    Y=sub(unit(1,14),unit(5,14))
    f=lambda k:suffix(A[k])
    goal41=add(f(41),mul((8-5*r)/7,unit(5,7)))
    common=(X,(6+5*r)/2,f(12))
    table={
        40:[(add(X,Y),9+7*r,f(28)),(sub(Y,X),3+2*r,f(24))],
        41:[common,(Y,(12+9*r)/2,f(68))],
        43:[common,(Y,(12+9*r)/2,mul(o/3,add(mul(2,f(49)),f(55))))]}
    counts=Counter()
    all0={40:set(),41:set(),43:set()}
    for tag,w in possible():
        i,=[i for i in table if bigger(w,f(i))]
        counts[i]+=1
        if i==41 and bigger(w,goal41):continue
        all0[i].add(tag)
        t=tuple(map(int,tag))
        pts=[center(matrix(x,t))for x in U0]
        for a,m,h0 in table[i]:
            assert m==-min(dot(a,dirs()[v])for v in (1,2,7))
            assert bigger(add(w,tuple(dot(a,p)/m for p in pts)),h0)
    assert counts=={40:54,41:54,43:54}
    assert all(set(obj[k])==all0[i]for k,i in ((1,40),(2,41),(4,43)))
    print('PASS direct seven-step sector checks.')

def main():
    import plane_equal
    records,obj=plane_equal.main()
    sectors(obj)
    basic_checks(records,obj)
    identities()
    check15(obj)
    testplus()
    joint_examples()
    relative_examples()
    switches()
    sharp()
    print('PASS all two-list and shortage tests.')
if __name__=='__main__':main()
