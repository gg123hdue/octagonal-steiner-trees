"""Checks for L < Q < T in the regular octagonal plane.
Use python -B -E -S -s gap.py from a fresh archive with GCC C++17.
The proof uses exact integers and Q(sqrt(2)), with no optimizer.
"""
from ordinary import *
from show_unsplit import gap12,gap7

def run_frames(dest):
    tr=dest/'trees.dat';stress=dest/'stress.dat'
    pool=dest/'pool.dat';res=dest/'pending.dat'
    with tr.open('w',encoding='ascii',newline='\n')as f:generate(8,f)
    with pool.open('w',encoding='ascii',newline='\n')as f:
        print(96,file=f)
        Y=sorted(B,key=lambda s:s in allsplit())
        assert Y[57]not in allsplit()and Y[58]in allsplit()
        for y in Y:
            print(' '.join(f'{t.a} {t.b} {t.d}'for t in y),file=f)
    def execute(name,*args):
        exe=dest/(name+('.exe'if os.name=='nt'else ''))
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-ftrapv',
            '-fsanitize=undefined','-fsanitize-undefined-trap-on-error',str(ROOT/(name+'.cpp')),
            '-o',str(exe)],check=True)
        y=subprocess.run([str(exe),*map(str,args),'8'],text=True,check=True,capture_output=True)
        return y.stderr.splitlines()
    p=execute('inventory',tr,stress)
    assert p[0].split()==['ALL','1206595','53067','0','517540','535993','99995','0']
    print(p[0],flush=True)
    p=execute('catalog_gap',stress,pool,res)
    assert p[-1].split()=='DONE 99995 graphs 299191 lines 295307 automatic 3884 pending'.split()
    print(p[-1],flush=True)
    return stress,res
def gapcells():
    J=[]
    S=[ev(s)for s in allsplit()]
    for a,(i,F,T0)in enumerate(jobs()):
        W=poly(i,F)
        e=ev(suffix(A[i]))
        U={}
        for v in sorted(W):
            w=clear(v+(o,))
            m=sum(1<<k for k,c in enumerate(v)if c>0)
            vals=[eval_min(g,w)for g in S]
            assert min(vals)>=0
            b=sum(1<<j for j,g in enumerate(vals)if not g)
            s=eval_min(e,w)
            assert s<=0
            U[v]=(b,w,m,s<0)
        J.append((W,U))
        print('branch',a,'vertices',len(U),'gap',sum(g for *_,g in U.values()),'nonsplit',sum(not b for b,*_ in U.values()),flush=True)
    assert [len(W)for W,U in J]==[98,65,53,250,246]
    assert [sum(g for *_,g in U.values())for W,U in J]==[41,23,22,103,103]
    return J
def cube(U,V):
    a=-1;m=0;g=False
    for v in V:
        b,w,s,p=U[v]
        a&=b;m|=s;g=g or p
    return not a and m&1!=0 and g
def hit(c,U):
    y=ev(c)
    V=[];strict=False
    for v,(b,w,m,g)in U.items():
        s=eval_min(y,w)
        strict|=s<0
        if s<=0:V.append(v)
    if strict:return -1,V
    if not cube(U,V):return 1,V
    return 0,V

def candidatesgap(J,stress,res):
    P=retained(res)
    assert (len(P),sum(map(len,P.values())))==(2713,3884)
    print('pending',len(P),sum(map(len,P.values())),flush=True)
    keys=set(BAD+[STAR])|{k for U in P.values()for k in U}
    G={k:(t,m)for k,t,m in read8(stress)if k in keys}
    assert keys==set(G)
    weak=exceptional({k:G[k]for k in BAD+[STAR]})
    assert len(weak)==14
    out=[]
    for a,(W,U)in enumerate(J):
        assert all(hit(c,U)[0]==1 for c in weak)
        C=Counter(); kept=[]
        for c,L in P.items():
            status,V0=hit(c,U)
            if status==1:continue
            for key in L:
                label='weak' if key in BAD else 'star'if key==STAR else 'other'
                C[label,status]+=1
                if key in BAD:continue
                assert status==0 or key==STAR
                t,w=G[key]
                assert 1-q<t<2*q and min(w.values())>0
                kept.append((key,tuple(w.items()),c,V0,status))
        assert C=={('other',0):(10,8,6,11,10)[a],('weak',-1):4,('star',-1):1}
        print('Branch',a,'retained rows',C,flush=True)
        out.append(kept)
    return out

def nongap(U,kept,a):
    count=Counter();groups={}
    for key,I0,c,V0,status in kept:
        if key==STAR:continue
        assert status==0
        T=levels_by(I0,c)
        for s in range(1,128,2):
            V0a=frozenset(v for v in V0 if U[v][2]&s==U[v][2])
            m=0
            for v in V0a:m|=U[v][2]
            if m!=s or not cube(U,V0a):continue
            I=tuple(j for j in range(7)if s>>j&1)
            count['masks']+=1
            for seq in product(*(T[k]for k in I)):
                if not compatible(seq):continue
                count['sequences']+=1
                tag=tuple(max(k for k,g in zip(I,seq)if g>>r0&1)for r0 in range(28))
                tag,d,h=normed(key,tag)
                K0=tag,d,h,s
                if K0 in groups:assert groups[K0]==V0a
                groups[K0]=V0a
    assert count=={'masks':(28,40,22,35,47)[a],'sequences':(28,44,22,43,61)[a]}
    assert len(groups)==(14,22,14,27,39)[a]
    print('Nonexceptional branch',a,count,'templates',len(groups),flush=True)
    return groups

def check_non(U,G0,a):
    counts=Counter();A0=set()
    D={v:(b|int(not g)<<600,m)for v,(b,w,m,g)in U.items()}
    for (t,d,h,s),vs in G0.items():
        Y,X=equations(t,d,h)
        W=clearcell(vs)
        value=add(*Y)
        assert all(dot(value,v)==1 for v in vs)
        for c in Y:
            if test(W,c)[0]<0 or gt(c,vs,D,s):
                counts['length']+=1
        for e,k in zip(PAIRS,h):
            y=demandV(t,e)
            if k>=0:
                assert projZ(X,e,k)==y
                for m in ((k-1)%8,(k+1)%8):
                    f=sub(y,projZ(X,e,m))
                    if test(W,f)[0]<0:counts['badsector']+=1
                    if gt(f,vs,D,s):counts['sector']+=1
            else:
                choices=[sub(projZ(X,e,m),y)for m in range(8)]
                good=[c for c in choices if test(W,c)[0]>=0]
                if not good or all(gt(c,vs,D,s)for c in good):
                    counts['noncontact']+=1;A0.add((d,h,e))
    assert counts=={'sector':(8,4,4,12,18)[a]}and not A0
    print('Heading ties',counts['sector'],flush=True)
    assert all(len(symmetry(t))==1 for t,d,h,s in G0)
    assert all(staralign(d,h)==None for t,d,h,s in G0)
    pairs0(D,G0,a)

def pairs0(D,G,k):
    Z=defaultdict(list);Y=Counter()
    for (t,d,h,s),vs in G.items():
        assert eligible(vs,D,s) and s==sum(1<<a for a in set(t))
        Z[t].append((d,h,s,vs))
    assert len(Z)==(10,18,12,21,30)[k]
    print('distinct tags',len(Z),flush=True)
    for t,P0 in Z.items():
        for a,A in enumerate(P0):
            for B in P0[a:]:
                s=A[2];V0=A[3]&B[3]
                if not eligible(V0,D,s):continue
                for i,j in symmetry(t):
                    for m in range(8):
                        if A==B and (i,j,m)==(0,1,0):continue
                        Y['tried']+=1
                        U=testA(D,t,A,B,i,j,m,V0)
                        if not U:continue
                        Y['compatible']+=1
                        d1,h1=orient(*B[:2],i,j,m)
                        eq={(r,k>=0)for r,k in enumerate(A[1])}=={(r,k>=0)for r,k in enumerate(h1)}
                        assert eq and d1==A[0]
                        assert all(matches(t,A,B,i,j,m,vs)for vs in U)

    assert Y=={'tried':(130,170,114,237,345)[k],'compatible':(4,2,2,6,9)[k]}
    print('Compatible ordered pairs',Y,flush=True)


@lru_cache(None)
def sbranch(P):
    f=sum(a for (i,j),a in m.items()if P[i]!=P[j])
    S=[]
    for i,j in combinations(sorted(set(P)),2):
        S.append(tuple(i if a==j else a for a in P))
    return f,S
@lru_cache(None)
def sparet(P):
    if len(set(P))==1:return ((),)
    f,S=sbranch(P)
    return tuple((f,)+x for x in pareto(y for V in S for y in sparet(V)))
def starall(U):
    @lru_cache(None)
    def ok(p):return hit(p,U)[0]<=0
    out=[]
    def visit(P,c,T0):
        if not any(ok(c+v)for v in sparet(P)):return
        f,S=sbranch(P)
        d=c+(f,)
        if len(S)==1:
            H0=''.join(str(next(i for i,A in enumerate(T0+[P,S[0]])if A[a]==A[b])-1)for a,b in PAIRS)
            out.append((H0,d));return
        for V in S:visit(V,d,T0+[P])
    visit(tuple(range(8)),(),[])
    print('histories',len(out),'profiles',len(set(c for t,c in out)),ok.cache_info(),flush=True)
    return out

def starcases(J):
    T0=[];groups=[]
    for a,(W,U)in enumerate(J):
        T1=starall(U)
        i,F,J0=jobs()[a]
        assert len(T1)==(18,54,9,18,54)[a]
        assert {t for t,c in T1 if hit(c,U)[0]<0}=={t for t,c in J0}
        assert all(c==terms(tuple(map(int,t)))[0]for t,c in T1)
        Y={t for t,c in T1}
        for v in three(i).values():assert ''.join(map(str,v))in Y
        T0.append(T1);groups.append(Y)
    # Reuse the earlier profile comparisons, with these independently
    # regenerated histories instead of the smaller open-domain lists.
    _,jsets=zerorecords()
    profiles_equal(groups,jsets)
    return T0

def closedlevel(J,T0):
    records=set()
    for a,((W,U),J0)in enumerate(zip(J,T0)):
        i,F,J1=jobs()[a]
        C=set(w for t,c in J0 for w in sym(t))
        assert len(C)==16*len(J0)
        for tag,f in J0:
            V0=cut(W,mul(-1,f),-o,8+len(F))
            for x in V0:
                b=tuple(sum(x[:j+1],z)for j in range(7))
                H0=tuple(b[int(j)]for j in tag)
                t=1-dot(f,x)
                assert 1-t==price(H0)
                strict=dot(suffix(A[i]),x)<1
                records.add((H0,t,strict,a))
        print('branch',a,'records',len(records),flush=True)
    print('all records',len(records),flush=True)
    return records

def tests(records):
    rows,labels=eqrows(records)
    print('Distinct closed records',len(rows),'strict',sum(s for L,s in labels),flush=True)
    assert (len(records),len(rows),sum(s for L,s in labels))==(1721,1363,1050)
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
        for v in ((z,)*14,dirs()[1],dirs()[2]):
            p=add(row[:14],mul(row[-2],v))
            ell=lengths(p)
            assert position(ell)==p
            assert min(ell)>=0 and (not strict or min(ell)>0)
    print('All heading, sign and arm tests passed.',flush=True)
    # The earlier row 29 was weak at one now-interior gap vertex.
    # Replace it by the simple 93 force in Section 7.
    L=json.loads((ROOT/'gateforces3.json').read_text(encoding='ascii'))
    assert len(L)==36
    left=set(range(132))-{38}
    for j,row in enumerate(L):
        f=witness(row) if j!=29 else (2-2*r,r-2,z,4-3*r,r-2,2-2*r,r-1,-o,2-r,2*r-2,2-r,2*r-2,2*r-2,2-r)
        assert len(f)==14 and Q.check(f,ZERO,True,o)
        left={k for k in left if not good(f,gen()[k])}
    assert not left
    fanchecks(Q,False)


def three(i):
    return {k:v for k,v in target(i).items()if i!=41 or k=='A'}
def cutlines(i):
    return sorted(set(it for t in three(i).values()for it in terms(t)[:3 if i==43 else 2]))
def subpieces(i,F,W):
    pieces=[W]
    for j,y in enumerate(cutlines(i),8+len(F)):
        Q=[]
        for V0 in pieces:
            signs={int(v>0)-int(v<0)for x in V0 for v in [dot(y,x)-1]}
            if not {1,-1}<=signs:Q.append(V0)
            else:
                Q.append(cut(V0,y,o,j));Q.append(cut(V0,mul(-1,y),-o,j))
        pieces=Q
    return pieces
@lru_cache(None)
def vertexS(v):
    w=clear(v+(o,))
    s=sum(1<<j for j,x in enumerate(v)if x>0)
    a=[eval_min(g,w)for g in splitrows()]
    b=[eval_min(g,w)for g in singlesrows()]
    assert min(a+b)>=0
    return sum(1<<j for j,x in enumerate(a)if x==0),s,sum(1<<j for j,x in enumerate(b)if x==0)
@lru_cache(None)
def splitrows():return tuple(map(ev,allsplit()))
@lru_cache(None)
def singlesrows():return tuple(map(ev,B))
@lru_cache(None)
def value0(t,d,h):
    return ev(add(*equations(t,d,h)[0]))
@lru_cache(None)
def starsigns(i,v):
    def rel(a):
        t=dot(a,v)-1
        return int(t>0)-int(t<0)
    return tuple(tuple(rel(y)for y in terms(t))for t in three(i).values())
def faces0(a,W,Y):
    i,F,J0=jobs()[a]
    T0=three(i)
    nF=0;seen=set();data={}
    for W0 in subpieces(i,F,W):
        V0=tuple(W0);nF+=1
        flags=[vertexS(v) for v in V0]
        incr=[dot(suffix(A[i]),v)<1 for v in V0]
        testrows=sorted(set(1<<j for m in W0.values()for j in iterbits(m)))
        borders=[sum(1<<j for j,v in enumerate(V0)if W0[v]&k)for k in testrows]
        signs=[starsigns(i,v)for v in V0]
        active={}
        for t,d,h,s in Y:
            y=value0(t,d,h)
            H0=sum(1<<j for j,v in enumerate(V0)if eval_min(y,vec0(v+(o,)))==0)
            assert all(eval_min(y,vec0(v+(o,)))>=0 for v in V0 if vertexS(v)[1]&s==vertexS(v)[1])
            active.setdefault(s,[]).append(((t,d,h,s),H0))

        visited=set()
        def visit(F0):
            if not F0 or F0 in visited:return
            visited.add(F0)
            U=tuple(iterbits(F0))
            b=-1;s=0;l=False;sing=-1
            for j in U:
                g,m,u0=flags[j];b&=g;s|=m;l|=incr[j];sing&=u0
            if b or not s&1 or not l:return
            D0=frozenset(V0[j]for j in U)
            if D0 not in seen:
                seen.add(D0)
                def direction(k,n):
                    vals={signs[j][k][n]for j in U}
                    assert not {-1,1}<=vals
                    return sum(vals)
                Q0={}
                for k,(c0,t)in enumerate(T0.items()):
                    w=direction(k,0)
                    if w==1:continue
                    for j in ((2,3)if i==43 else (2,)):
                        v=direction(k,j-1)
                        if v==1:continue
                        assert max(w,v)==0
                        u=tuple(max(j for j in range(g+1)if s>>j&1)for g in t)
                        Q0.setdefault((u,0 if w==0 else j),c0+str(j))
                cases=[k for k,r0 in active.get(s,[])if r0&F0==F0]
                assert bool(cases)==bool(sing),(a,s,sing,len(cases))
                price1=bool(sing)or direction(0,1)==0
                if i==43:price1|=direction(0,2)==0
                if i!=41:price1|=max(direction(2,0),direction(2,1))==0
                assert price1==bool(Q0 or cases)
                if Q0 or cases:
                    ordinary=buckets(cases,D0,None)
                    n=len(ordinary)
                    order=Counter(t for t,y in ordinary)
                    assert all(v==1 for v in order.values())
                    for t,j in Q0:
                        u=tuple(map(int,min(sym(tuple(map(str,t))))))
                        order[u]+=1
                    dist=tuple(sorted(order.values(),reverse=True))
                    names=tuple(Q0.values())
                    data[D0]=(i,s,n,names,sing,dist)
            for g in borders:
                t=F0&g
                if t!=F0:visit(t)
        visit((1<<len(V0))-1)
    print('branch',a,'pieces',nF,'faces',len(seen),'price 1',len(data),
            'max',max(j+len(t)for i,s,j,t,u1,dist in data.values()),flush=True)
    assert nF==(3,2,1,2,2)[a] and len(seen)==(312,144,72,472,464)[a]
    assert len(data)==(292,124,68,456,444)[a]
    return data

def elim(F,n):
    L=[];P=[]
    for v in F:
        y=v
        for i,p in zip(P,L):
            if y[i]!=0:y=sub(y,mul(y[i],p))
        a=next((j for j,b in enumerate(y)if b!=0),None)
        if a==None:continue
        y=mul(1/y[a],y)
        L=[sub(p,mul(p[a],y))if p[a]!=0 else p for p in L]
        P.append(a);L.append(y)
        if len(L)==n:break
    return L,P
def ker(F,n):
    L,P=elim(F,n)
    out=[]
    for j in range(n):
        if j in P:continue
        v=list(unit(j,n))
        for i,p in zip(P,L):v[i]=-p[j]
        out.append(tuple(v))
    return out
def split_eq(F):
    V=ker(sorted(F),7)
    return [tuple(R(a.b,0,a.d)for a in v)for v in V]
def field_possible(F):
    vs=tuple(sorted(F));E0=split_eq(vs)
    rows=elim([tuple(dot(y,v)for v in vs)for y in E0],len(vs))[0]
    if not rows:return True
    n=len(rows)
    assert n<=3
    for C in combinations(tuple(zip(*rows)),n-1):
        Q=ker(C,n)
        if len(Q)!=1:continue
        w=add(*(mul(t,v)for t,v in zip(Q[0],rows)))
        assert any(x!=0 for x in w)
        if min(w)>=0 or max(w)<=0:return False
    return True
def checkgap(D):
    all0=Counter(n+len(t)for i,s,n,t,g in D.values())
    strict=Counter(n+len(t)for i,s,n,t,g in D.values()if s==127)
    print('All faces',len(D),sorted(all0.items()),flush=True)
    print('Strict faces',sum(strict.values()),sorted(strict.items()),flush=True)
    assert all0=={1:238,2:355,3:256,4:131,5:43,6:20,7:1,8:7,10:4,12:1}
    assert strict=={1:72,2:121,3:100,4:52,5:24,6:7,7:1}
    peaks={};other=[]
    for k,i in enumerate((40,41,43)):
        U=[j for j in D.values()if j[0]==i]
        M=[n+len(t)for j,s,n,t,g in U]
        V0=[n+len(t)for j,s,n,t,g in U if s==127]
        assert len(U)==(348,68,640)[k] and len(V0)==(139,19,219)[k]
        print('i',i,'max',max(M),'strict',max(V0),'both counts',len(U),len(V0),flush=True)
    for F,(i,s,n,t,g)in D.items():
        num=n+len(t)
        if num==12 or s==127 and num==7:
            assert i==43 and num not in peaks
            peaks[num]=F
            assert {j for j in range(98)if suffix(A[j])in [B[k]for k in iterbits(g)]}=={14,37,42}
            assert (s,n,t)==((95,8,('A2','A3','C2','C3'))if num==12 else(127,3,('A2','A3','B2','C2')))
        if num>=3 and field_possible(F):other.append((i,s,n,t,list(iterbits(g)),len(F),ker(F,7)))
    for k,f in ((12,gap12),(7,gap7)):
        x=f()
        assert {normalize_x(v)for v in peaks[k]}=={(z,)*6+(o,),x[:-1]+(x[-2],)}
    assert len(other)==2 and all(i==43 and s==95 for i,s,*_ in other)
    assert sorted([(n,t,g,c)for i,s,n,t,g,c,e in other])==[(2,('A3','C3'),[40],12),(4,(),[37],13)]
    print('Two possible high faces over fields omitting sqrt(2)',other,flush=True)
    print('Sharp bounds 12, 7 and arithmetic bounds 4, 2.',flush=True)
def count(J,Y0):
    data={}
    for a,((W,U),Y)in enumerate(zip(J,Y0)):
        D0=faces0(a,W,Y)
        for v,d0 in D0.items():
            if v in data:assert data[v]==d0
            data[v]=d0
    total=Counter(d[0]for *_,d in data.values())
    strict=Counter(d[0]for i,s,n,t,g,d in data.values()if s==127)
    print('Largest multiplicity at prescribed order and demand',total,strict,flush=True)
    assert total=={1:958,2:88,3:10}and strict=={1:359,2:18}
    for i,s,n,t,g,d in data.values():
        if n+len(t)==12:assert d==(3,3,1,1,1,1,1,1)
        if n+len(t)==7 and s==127:assert d==(2,1,1,1,1,1)
    checkgap({F:t[:-1]for F,t in data.items()})

def checkstargraphs():
    isometry_test()
    for i,G0 in Gs.items():
        cycles=sum(1 for I in permutations(range(1,8))if all(pair(a,b)in G0 for a,b in zip((0,)+I,I+(0,))))
        assert cycles==dict(base=2,aug=6,minus12=4,minus23=4)[i]
    print('All four exceptional contact graphs verified.',flush=True)

def main_checked(stress,res):
    J=gapcells()
    Y=candidatesgap(J,stress,res)
    Y0=[]
    for a,((W,U),kept)in enumerate(zip(J,Y)):
        Y1=nongap(U,kept,a)
        check_non(U,Y1,a)
        Y0.append(Y1)
    atlas=sorted(set.union(*map(set,Y0)))
    assert len(atlas)==75
    assert json.loads((ROOT/'gap-atlas.json').read_text(encoding='ascii'))==[[list(t),list(d),list(h),s]for t,d,h,s in atlas]
    from gap_table import coverage
    coverage(Y0)
    T0=starcases(J)
    tests(closedlevel(J,T0))
    checkstargraphs()
    count(J,Y0)
    print('PASS. Rebuilt all 75 gap templates and the exceptional rules.',flush=True)

def run():
    with tempfile.TemporaryDirectory(dir=ROOT)as working:
        main_checked(*run_frames(Path(working)))
if __name__=='__main__':run()
