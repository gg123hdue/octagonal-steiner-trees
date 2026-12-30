"""Certificate for the unsplit eight-terminal region L = Q < T.
Uses the standard library with exact arithmetic and two C++17 enumerators.
Run with assertions enabled in a fresh extraction. No optimizer.
"""
from plane_equal import *
from frames import pathseq,generate
from weak_cases import BAD,STAR,exceptional
from collections import defaultdict
import tempfile,subprocess,os,sys

@lru_cache(None)
def allsplit():
    out=tuple(sorted(separate()))
    assert len(set(out))==len(out)==569
    return out

@lru_cache(None)
def direct():
    I={j for j,g in enumerate(A)if suffix(g)not in allsplit()}
    assert len(I)==60
    return I

def run_frames(dest):
    tr=dest/'trees.dat';stress=dest/'stress.dat'
    pool=dest/'pool.dat';res=dest/'pending.dat'
    with tr.open('w',encoding='ascii',newline='\n')as f:generate(8,f)
    with pool.open('w',encoding='ascii',newline='\n')as f:
        print(98,file=f)
        for i in sorted(range(98),key=lambda i:i not in direct()):
            print(' '.join(f'{t.a} {t.b} {t.d}'for t in suffix(A[i])),file=f)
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
    p=execute('catalog_equal',stress,pool,res)
    assert p[-1].split()=='DONE 99995 graphs 299191 lines 295323 automatic 3868 pending'.split()
    print(p[-1],flush=True)
    return stress,res
def read8(p):
    with p.open(encoding='ascii') as fp:
        for line in fp:
            w,s,h,*U=line.split()
            i,a,b,d,*L=map(int,U)
            yield (w,s,h),R(a,b,d),{divmod(e,10):R(x,y,c)for e,x,y,c in zip(*[iter(L)]*4)}


def retained(res):
    P={}
    for ln in res.read_text().splitlines():
        w,s,h,*F=ln.split();b=map(int,F)
        c=tuple(R(a,b,d) for a,b,d in zip(*[b]*3))
        P.setdefault(c,[]).append((w,s,h))
    return P
def ev(y):
    return [(i,a,b)for i,(a,b)in enumerate(clear(y+(-o,)))if a or b]


def cells():
    out={}
    F=[suffix(f)for f in A]
    for j in sorted(direct()):
        # Slice the nonnegative simplex F[j]<=1 by all other lower bounds.
        W=poly(j,[a for i,a in enumerate(F)if i!=j])
        out[j]=tuple(v for v in W if dot(F[j],v)==1)
        assert out[j]
    V0=set(v for vset in out.values()for v in vset)
    assert len(V0)==1631
    S=[ev(s)for s in allsplit()]
    D={}
    for v in sorted(V0):
        w=clear(v+(o,))
        m=sum(1<<k for k,c in enumerate(v)if c>0)
        vals=[eval_min(g,w)for g in S]
        assert min(vals)>=0
        b=sum(1<<j for j,g in enumerate(vals)if not g)
        D[v]=(b,w,m)
    assert sum(not b for b,w,m in D.values())==81
    print('Normalized vertices',len(D),'without active split',81,flush=True)
    return D
def hold(c,D):
    y=ev(c)
    ac=-1;pos=False;mask=0;U=[]
    for v,(b,w,m)in D.items():
        s=eval_min(y,w)
        assert s>=0,(v,c)
        if s:continue
        ac &=b
        mask |=m
        U.append(v)
    return U,mask,not ac and mask&1!=0

def candidates8(D,stress,res):
    P=retained(res)
    assert len(P)==2699 and sum(map(len,P.values()))==3868
    keys=set(BAD+[STAR])|{k for U in P.values()for k in U}
    G={k:(t,m)for k,t,m in read8(stress)if k in keys}
    assert keys==set(G)
    weak=exceptional({k:G[k]for k in BAD+[STAR]})
    assert len(weak)==14 and not any(hold(c,D)[2]for c in weak)
    kept=[];bad=0;n=0
    for c,L in P.items():
        bad+=sum(key in BAD for key in L)
        if all(key in BAD for key in L):continue
        U,m0,ok=hold(c,D)
        if not ok:continue
        n+=1
        for key in L:
            if key in BAD:continue
            t,w=G[key]
            assert 1-q<t<2*q and min(w.values())>0
            kept.append((key,tuple(w.items()),c,U,m0))
    assert (bad,n,len(kept),len({k for k,*_ in kept}))==(8,64,124,82)
    print('Profile survivors',n,'records',len(kept),'diagrams',82,flush=True)
    return kept
def normed(k,H0):
    d,T,h=info(k)
    def go(i,s,m):
        I=[(i+s*j)%8 for j in range(8)]
        D=tuple((m+s*d[a])%8 for a in I)
        def contact(a,b):
            x=pair(a,b)
            if x not in h:return -1
            return (m+s*(h[x]+4*(a>b))-int(s<0))%8
        edges=tuple(contact(I[a],I[b])for a,b in PAIRS)
        tag=tuple(H0[PAIRS.index(pair(I[a],I[b]))]for a,b in PAIRS)
        return tag,D,edges
    return min(go(i,s,m)for i in range(8)for s in (1,-1)for m in ((0,4)if s==1 else(6,2)))

def parttag(U):
    n=0
    for l,(i,j)in enumerate(PAIRS):
        if U[i]!=U[j]:n|=1<<l
    return n
@lru_cache(None)
def parts8():
    sets=[{}for _ in range(7)]
    def advance(U):
        if len(set(U))==1:return
        k=8-len(set(U))
        if U in sets[k]:return
        sets[k][U]=parttag(U)
        for a,b in combinations(sorted(set(U)),2):
            advance(tuple(a if t==b else t for t in U))
    advance(tuple(range(8)))
    return sets
@lru_cache(None)
def levels_by(G,c):
    T=[[]for _ in range(7)]
    for k,Y in enumerate(parts8()):
        for P,u0 in Y.items():
            y=sum((v for (i,j),v in G if P[i]!=P[j]),z)
            if y==c[k]:T[k].append(u0)
    return T

def compatible(U):
    H0=-1
    for t in U:
        if H0&t!=t:return False
        H0=t
    return True


def generate_cases(D,kept):
    count=Counter();groups={}
    for key,I0,c,U,m0 in kept:
        T=levels_by(I0,c)
        for s in range(1,128,2):
            if s&m0!=s:continue
            V0=frozenset(v for v in U if D[v][2]&s==D[v][2])
            a,b=-1,0
            for v in V0:
                mask,w,t=D[v];a&=mask;b|=t
            if a or b!=s:continue
            I=tuple(j for j in range(7)if s>>j&1)
            count['masks']+=1
            for seq in product(*(T[k]for k in I)):
                if not compatible(seq):continue
                count['sequences']+=1
                tag=tuple(max(k for k,g in zip(I,seq)if g>>r0&1)for r0 in range(28))
                tag,d,h=normed(key,tag)
                K0=tag,d,h,s
                if K0 in groups:assert groups[K0]==V0
                groups[K0]=V0
    assert count=={'masks':1018,'sequences':1888}and len(groups)==939
    print('Masks 1018, nested partitions 1888, normalized charts 939.',flush=True)
    return {v:(b,m)for v,(b,w,m)in D.items()},dict(sorted(groups.items()))

@lru_cache(None)
def methods(d,h):
    X=pathseq(d)
    M=sorted(set(a[:i]for a in X for i in range(1,len(a)+1)))
    assert len(M)==13
    mat=tuple(tuple(V[p[-1]][s]*int(y[:len(p)]==p) for p in M)for y in X[1:]for s in range(2))
    E=[(e,c)for e,c in zip(PAIRS,h)if c>=0]
    D0=[proj(i,j,k)for (i,j),k in E]
    AP=[tuple(dot(y,b)for b in zip(*mat))for y in D0]
    C=inv(AP)
    return X,M,mat,E,C
def equations(tag,d,h):
    X,M,mat,E,C=methods(d,h)
    step=[tag[PAIRS.index(e)]for e,k in E]
    Y=[tuple(sum((a for a,k in zip(row,step)if k>=j),z)for j in range(7))for row in C]
    Z=[tuple(dot(v,t)for t in zip(*Y))for v in mat]
    return Y,Z
def projZ(Z,e,k):return tuple(dot(proj(*e,k),v)for v in zip(*Z))
def clearcell(Q):
    return [clear(v)for v in Q]
def test(W,c):
    y=clear(c)
    a=[(i,b,d)for i,(b,d)in enumerate(y)if b or d]
    S=set(eval_min(a,v)for v in W)
    return (min(S),max(S))
def demandV(tag,e):return U0[0][:tag[PAIRS.index(e)]+1]+(z,)*(6-tag[PAIRS.index(e)])

def orient(d,h,i,s,m):
    I=[(i+s*j)%8 for j in range(8)]
    D=tuple((m+s*d[a])%8 for a in I)
    def contact(a,b):
        x=pair(a,b);z=h[PAIRS.index(x)]
        if z<0:return -1
        return (m+s*(z+4*(a>b))-int(s<0))%8
    edges=tuple(contact(I[a],I[b])for a,b in PAIRS)
    return D,edges
@lru_cache(None)
def symmetry(t):
    return [(i,s)for i in range(8)for s in (1,-1)if t==tuple(t[PAIRS.index(pair((i+s*a)%8,(i+s*b)%8))]for a,b in PAIRS)]
def gt(y,vs,D,s):
    C=-1;M=0
    for v in vs:
        if dot(y,v)!=0:continue
        b,m=D[v];C&=b;M|=m
    return C==0 and M==s
def eligible(vs,D,s):
    C=-1;M=0
    for v in vs:
        b,m=D[v];C&=b;M|=m
    return C==0 and M==s

def staralign(d,h):
    base=tuple(map(int,star[0]))
    headings=tuple(info(star)[2].get(e,-1)for e in PAIRS)
    for i in range(8):
        for s in (1,-1):
            for m in range(8):
                if orient(d,h,i,s,m)==(base,headings):return i,s,m
def stars(D,G):
    R0={}
    for (t,d,h,s),vs in G.items():
        k=staralign(d,h)
        if k==None:continue
        i,a,m=k
        t0=tuple(t[PAIRS.index(pair((i+a*b)%8,(i+a*c)%8))]for b,c in PAIRS)
        assert t0 not in R0
        R0[t0]=s,vs
    return R0

def checkcells0(D,G):
    counts=Counter();A0=set()
    for (t,d,h,s),vs in G.items():
        Y,X=equations(t,d,h)
        W=clearcell(vs)
        value=add(*Y)
        assert all(dot(value,v)==1 for v in vs)
        for c in Y:
            assert test(W,c)[0]>=0
            assert not gt(c,vs,D,s)
        for e,k in zip(PAIRS,h):
            y=demandV(t,e)
            if k>=0:
                assert projZ(X,e,k)==y
                for m in ((k-1)%8,(k+1)%8):
                    f=sub(y,projZ(X,e,m))
                    assert test(W,f)[0]>=0
                    if gt(f,vs,D,s):counts['sector']+=1
            else:
                choices=[sub(projZ(X,e,m),y)for m in range(8)]
                good=[c for c in choices if test(W,c)[0]>=0]
                if not good or all(gt(c,vs,D,s)for c in good):
                    counts['noncontact']+=1;A0.add((d,h,e))
                    a,j,m=staralign(d,h)
                    assert pair((a+j)%8,(a+3*j)%8)==e
    print('Tests',counts,'extra pairs',len(A0))
    assert counts=={'sector':780,'noncontact':24}and len(A0)==3

@lru_cache(None)
def field(t,d,h):
    return equations(t,d,h)[1]
@lru_cache(None)
def cover(t,d,h,e,k):
    return clear(sub(demandV(t,e),projZ(field(t,d,h),e,k)))
@lru_cache(None)
def vec0(v):
    return clear(v)
def hit(c,v):return eval_min([(i,b,m)for i,(b,m)in enumerate(c)if b or m],vec0(v))==0
def equality_sets(t,d,h,e,k,vs):
    j=h[PAIRS.index(e)]
    if j==k:return vs
    if (j-k)%8 not in (1,7):return frozenset()
    c=cover(t,d,h,e,k)
    return frozenset(v for v in vs if hit(c,v))
def ordered_e(i,s,e):
    a,b=[(i+s*u)%8 for u in e]
    return pair(a,b),4*int(a>b)
def testA(D,t,A,B,i,j,m,w0):
    d,h,s,vs=A
    d0,h0,s0,vs0=B
    assert s0==s
    d1,h1=orient(d0,h0,i,j,m)
    L=[]
    for e,k,u in zip(PAIRS,h,h1):
        if e[1]-e[0]not in(1,7):continue
        assert min(k,u)>=0
        if k==u:continue
        if (k-u)%8 in (3,4,5):return []
        L.append((e,k,u))
    O={w0}
    for e,k,u in L:
        a,r0=ordered_e(i,j,e)
        tmp=set()
        for k1 in ((k-1)%8,k,(k+1)%8):
            if (k1-u)%8 not in (0,1,7):continue
            k0=(j*(k1-m+int(j<0))-r0)%8
            v=equality_sets(t,d,h,e,k1,w0)&equality_sets(t,d0,h0,a,k0,w0)
            for v0 in O:
                U=v&v0
                if eligible(U,D,s):tmp.add(U)
        O={u for u in tmp if not any(u<v for v in tmp)}
        if not O:break
    return O
@lru_cache(None)
def x_at(t,d,h,v):
    X=field(t,d,h)
    return points(tuple(dot(x,v)for x in X))
def matches(t,A,B,i,j,m,vs):
    d,h,s,v0=A
    d0,h0,s0,v1=B
    for v in vs:
        X=x_at(t,d,h,v)
        Y=x_at(t,d0,h0,v)
        for a in range(1,8):
            y0,y1=sub(Y[(i+j*a)%8],Y[i])
            if X[a]!=rotate((y0,j*y1),m):return False
    return True

def paircheck(D,G):
    Z=defaultdict(list);Y=Counter()
    for (t,d,h,s),vs in G.items():
        assert eligible(vs,D,s) and s==sum(1<<a for a in set(t))
        Z[t].append((d,h,s,vs))
    assert len(Z)==524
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
    assert Y=={'tried':12637,'compatible':486}
    print('Compatible ordered pairs',Y,flush=True)

def starforce(D,G):
    L=json.loads((ROOT/'ordinary-forces.json').read_text(encoding='ascii'))
    assert len(L)==43
    C=[witness(y)for y in L]
    assert all(len(f)==14 for f in C)
    T=[{j for j,U in enumerate(gen())if j!=38 and good(f,U)}for f in C]
    R0=stars(D,G)
    assert len(R0)==30
    J=E0|{(1,3)}
    assert list(maps(J,J))==[tuple(range(8)),(4,3,2,1,0,7,6,5)]
    for tag,(s,vs)in R0.items():
        X={}
        for v in vs:
            x=tuple(sum(v[:j+1],z)for j in range(7))
            p=center(matrix(x,tag))
            X[v]=vec0(p+(o,))
        left=set(range(132))-{38}
        for f,trees in zip(C,T):
            if not left&trees:continue
            Y=ev(f);v0=set()
            for v,p in X.items():
                a=eval_min(Y,p)
                if a<0:break
                if not a:v0.add(v)
            else:
                if not eligible(v0,D,s):left-=trees
        assert not left
    print('All 30 exceptional templates pass the 43-force check.',flush=True)

def partfaces(D,M):
    X=defaultdict(set)
    labels=defaultdict(set)
    active=[sum(1<<j for j,(v,(b,m))in enumerate(D.items())if v[k]==0)for k in range(7)]
    sectors=[sum(1<<j for j,(v,(b,m))in enumerate(D.items())if eval_min(q0,vec0(v+(o,)))==0)for f in A for q0 in [ev(suffix(f))]]
    for i in sorted(direct()):
        F=sectors[i]
        seen=set()
        def visit(F):
            if not F or F in seen:return
            seen.add(F)
            a=-1;s=0
            mask=F
            while mask:
                j=(mask&-mask).bit_length()-1
                b,m=M[j];a&=b;s|=m
                if not a and s==127:break
                mask&=mask-1
            if a or not s&1:return
            X[s].add(F)
            labels[F].add(i)
            for G0 in active[1:]+sectors:
                v=F&G0
                if v!=F:visit(v)
        visit(F)
    return X,labels
def iterbits(F):
    while F:
        j=(F&-F).bit_length()-1;yield j
        F&=F-1

def buckets(cases,xset,D):
    result=[]
    for t,d,h,s in cases:
        a=d,h,s,xset
        matched=False
        for u,A in result:
            if t!=u: continue
            for i,j in symmetry(t):
                for m in range(8):
                    d1,h1=orient(d,h,i,j,m)
                    if d1!=A[0]:continue
                    if matches(t,A,a,i,j,m,xset):matched=True;break
                if matched:break
            if matched:break
        if not matched:result.append((t,a))
    return result


def normalize_x(v):
    x=tuple(sum(v[:i+1],z)for i in range(7))
    return mul(1/x[0],x) if x[0]>0 else x

def count_faces(D,G):
    Y,J=partfaces(D,list(D.values()))
    assert sum(map(len,Y.values()))==5134 and len(Y)==64
    V0=list(D)
    idx={v:j for j,v in enumerate(V0)}
    GT=defaultdict(list)
    for (t,d,h,s),vset in G.items():
        GT[s].append(((t,d,h,s),sum(1<<idx[v]for v in vset)))
    stats=Counter();strict=Counter();ordinary=Counter()
    peak={};pstrict=[];zone21=[]
    for s,X in Y.items():
        for F in X:
            cases=[k for k,H0 in GT[s]if F&H0==F]
            xset=frozenset(V0[j]for j in iterbits(F))
            m=len(buckets(cases,xset,D))
            assert 1<=m<=23
            stats[m]+=1
            if s==127:
                assert m<=8
                strict[m]+=1
                if len(J[F])==1 and not J[F]&{40,41,43}:ordinary[m]+=1
            if m==21:
                assert s==75 and J[F]=={0}and not any(staralign(d,h)for t,d,h,k in cases)
                zone21.append(frozenset(normalize_x(v)for v in xset))
            if m==23 or s==127 and m==8:
                assert not any(staralign(d,h)for t,d,h,k in cases)
                U=frozenset(normalize_x(v)for v in xset)
                if m==23:
                    assert s==75
                    peak[tuple(sorted(J[F]))]=U
                else:pstrict.append((tuple(sorted(J[F])),U))
    assert stats=={1:435,2:1234,3:1506,4:1007,5:469,6:267,7:103,8:72,
        9:7,10:13,12:7,14:2,16:6,18:2,21:1,23:3}
    assert strict=={1:69,2:326,3:531,4:380,5:209,6:58,7:15,8:1}
    assert ordinary=={1:41,2:10,3:3,4:2,7:1}
    a=(6-r)/4;b=(13-2*r)/8;c=(23-3*r)/14
    E=(z,)*6+(o,)
    X=(o,)*3+(4-2*r,)*4
    Y0=(o,a,a)+(b,)*4
    Z=(o,)+(c,)*6
    assert peak=={(0,4,5):{E,X,Y0},(0,14,15):{E,Y0,Z},(0,4,5,14,15):{E,Y0}}
    assert zone21==[{E,X,Y0,Z,(o,)*7}]
    P=(o,(111+84*r)/199,(238+8*r)/199,(578-9*r)/398,(-1350+1361*r)/398)+((274+245*r)/398,)*2
    assert pstrict==[((0,3,6,7,8,13,14,15),{E,P})]
    print('All 5134 faces. Counts before the exceptional chord test',sorted(stats.items()),flush=True)
    print('Strict lists',sorted(strict.items()),'ordinary open cells',sorted(ordinary.items()),flush=True)
    print('Exact maximum 23, strict maximum 8. Peak parameters verified.',flush=True)


def symmetries_of_sets(D,G):
    # Candidate automorphisms preserve the boundary cycle, the
    # directional leaf word, and the triangulation, including at G_*.
    a=(6-r)/4;b=(13-2*r)/8;c=(23-3*r)/14
    U=(o,)*3+(4-2*r,)*4
    M=(o,a,a)+(b,)*4
    V0=(o,)+(c,)*6
    O=(o,)*7
    E=(z,)*3+((2-r)/2,)*4
    R0=(o,)*4+(2*r-1,)*3
    wanted={(1,frozenset([O])),(3,frozenset([O,V0])),
            (9,frozenset([O,U])),(9,frozenset([U])),(9,frozenset([U,E])),
            (11,frozenset([O,U,M,V0])),(17,frozenset([O,R0]))}
    meetings=[]
    for (t,d,h,s),vs in G.items():
        y=d,h,s,vs
        W=tuple(k>=0 for k in h)
        for i,j in symmetry(t):
            for m in range(8):
                if (i,j,m)==(0,1,0):continue
                d1,h1=orient(d,h,i,j,m)
                if d!=d1 or W!=tuple(k>=0 for k in h1):continue
                assert (i,j,m)==(4,1,4)
                assert matches(t,y,y,4,1,4,vs)
                assert staralign(d,h)==None
                assert (s,frozenset(normalize_x(v)for v in vs))in wanted
                wanted.remove((s,frozenset(normalize_x(v)for v in vs)))
                for v in vs:
                    assert bool(D[v][0])==(normalize_x(v)in (E,R0))
                if s==9:meetings.append((t,y))
    assert not wanted and len(meetings)==3
    t,B0=meetings[0]
    for u,B1 in meetings[1:]:
        assert u==t
        U0=B0[3]&B1[3]
        assert {normalize_x(v)for v in U0}=={U}
        assert any(matches(t,B0,B1,i,j,m,U0)for i,j in symmetry(t)for m in range(8))
    print('Seven templates admit a half-turn. No other nonidentity symmetry.',flush=True)


def run_cases(D,G):
    checkcells0(D,G)
    paircheck(D,G)
    starforce(D,G)
    symmetries_of_sets(D,G)
    count_faces(D,G)
    expected=json.loads((ROOT/'ordinary-atlas.json').read_text(encoding='ascii'))
    assert expected==[[list(t),list(d),list(h),s]for t,d,h,s in sorted(G)]
    print('PASS. All templates agree with the query atlas.',flush=True)
def run():
    with tempfile.TemporaryDirectory(dir=ROOT)as working:
        stress,res=run_frames(Path(working))
        D=cells()
        kept=candidates8(D,stress,res)
        run_cases(*generate_cases(D,kept))
if __name__=='__main__':run()
