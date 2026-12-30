"""Exact one-chord reduction for the eight-terminal plane price candidate.
Only the Python standard library is used. All coefficients are in Q(sqrt(2)).
"""
from profiles import *
star=('36447002','126534','2313643547653')
d,tri,h=info(star)
def solve_shift(t,s,k):
    F=[force(i,t)for i in d]
    F[1]=sub(F[1],mul(s,H[k]))
    F[3]=add(F[3],mul(s,H[k]))
    P={(i,i+1):add(*F[:i+1])for i in range(7)}
    mu={}
    for (a,b),i in tri.items():
        l,v=(a,i),(i,b)
        f,g=H[h[l]],H[h[v]]
        t0=det(f,g)
        delta=sub(P[l],P[v])
        mu[l]=det(delta,g)/t0
        mu[v]=det(delta,f)/t0
        P[a,b]=sub(P[l],mul(mu[l],f))
        assert P[a,b]==sub(P[v],mul(mu[v],g))
    j=H[h[0,7]]
    mu[0,7]=dot(P[0,7],j)/dot(j,j)
    mu[1,3]=s
    return mu,det(P[0,7],j)
def stationary(s,k):
    A=solve_shift(z,s,k)[1];B=solve_shift(o,s,k)[1]
    assert B!=A;t=A/(A-B)
    mu,E0=solve_shift(t,s,k)
    assert E0==0
    leaves=[O]*8;normals=dict(h);normals[1,3]=k
    for (i,j),c in mu.items():
        a=mul(c,H[normals[i,j]])
        leaves[i]=add(leaves[i],a);leaves[j]=sub(leaves[j],a)
    assert leaves==[force(i,t)for i in d]
    return mu,t
def direction(k):
    a,x=stationary(z,k)
    b,y=stationary(o,k)
    ray={e:b[e]-a[e]for e in a}
    walls=[(a[e]/(-v),e)for e,v in ray.items()if v<0]
    if y>x:walls.append(((2*q-x)/(y-x),(-1,0)))
    if y<x:walls.append(((x-(1-q))/(x-y),(-2,0)))
    s,ed=min(walls)
    C,v=stationary(s,k)
    return s,C,v,ed

def joined(U,V):
    @lru_cache(None)
    def weight(a,b):
        return tuple(sum((v for (i,j),v in c.items()if ((a>>i)&1 and (b>>j)&1) or ((b>>i)&1 and (a>>j)&1)),z)for c in (U,V))
    @lru_cache(None)
    def visit(p):
        if len(p)==1:return ((),)
        A=list(combinations(p,2))
        C=tuple(sum(v)for v in zip(*(weight(a,b)for a,b in A)))
        rest=[]
        for a,b in A:
            if max(weight(a,b))>0:
                rest.extend(visit(tuple(sorted([x for x in p if x!=a and x!=b]+[a+b]))))
        return tuple(C+x for x in pareto(rest))
    return [(k[::2],k[1::2])for k in visit(tuple(1<<i for i in range(8)))]
def lifted(A):
    X=[[z]*7 for _ in range(7)]
    for i in range(7):
        X[i][i]=o
        if i>0:X[i][i-1]=-o
    E=(40,41,43)
    s=((0,1,2,3,5),(0,1,4,5,2),(0,3,4,5,1))
    G={}
    for j,I in zip(E,s):
        pair=[]
        for C,H in [(2+3*r,(4-7*r,r-2,r,-5*r,4-r)),(12-4*r,(4-6*r,10*r-16,10*r-16,z,20-16*r))]:
            T=[z]*7
            for k,v in zip(I,H):T[k]=v
            T[5]+=C
            pair.append(add(A[j],mul(o/28,T)))
        G[j]=pair
    c,d,e,t=(8-5*r)/7,(3-r)/7,(4*r-5)/7,(13*r-18)/28
    H={40:(add(A[40],mul(c,X[3])),add(G[40][1],mul(-e,X[3]),mul(-d,X[4]))),
        41:(add(A[41],mul(t,X[2])),),
        43:(add(A[43],mul(c,X[5])),add(G[43][1],mul(-e,X[5])))}
    return G,H
def data():
    A=[decode(x)for x in (ROOT/'rowsd5.dat').read_text().splitlines()]
    G,H=lifted(A)
    B=[suffix(f) for j,f in enumerate(A)if j not in G]
    B+=[suffix(H[41][0])]
    assert len(B)==len(set(B))==96
    return A,G,H,B

def bigger(A,B):return all(x>=y for x,y in zip(A,B,strict=True))

def separate():
    old={j:[]for j in range(2,8)}
    for ln in (ROOT/'prices.low').read_text(encoding='ascii').splitlines():
        old[int(ln[0])].append(decode(ln[1:]))
    _,J=candidates(8,old,[])
    assert len(J)==569
    return J

def singles(B):
    D=set()
    for s in seeds():
        if s==star:continue
        _,c=graph(s)
        D.update(lines(c))
    S=D|separate()
    rows=sorted(pareto(sorted(S)))
    assert len(D)==179 and len(S)==748 and len(rows)==168 and set(B)<=set(rows)
    print('Single rows',len(D),'from other graphs,',len(S)-len(D),'from splits,',len(rows),'minimal,',len(B),'retained.')
    return sorted(set(rows)-set(B))

def targets(A,G,H):
    P=[(i,A[i],G[i][1])for i in G]+[(43,A[43],G[43][0])]
    P.extend((i,*H[i])for i in (40,43))
    T={(suffix(x),suffix(y)):3 if y==G[i][0]else 2 for i,x,y in P}
    assert len(T)==6
    return T

def redundant(A,G,H):
    # One extra pair is lower than all 96 linear terms somewhere.
    # Its FIRST entry is at least f41 and dominates a convex average
    # of three retained single terms and the second arm of pair 41.
    c,e=(8-5*r)/7,(4*r-5)/7
    gap=(z,z,z,z,-o,o,z)
    x,y=add(A[41],mul(c,gap)),add(G[41][1],mul(-e,gap))
    l=[490-42*r,264+164*r,16+25*r,224-147*r]
    w=[H[41][0],A[47],A[37],G[41][1]]
    assert min(l)>0 and sum(l)==994
    assert bigger(suffix(x),suffix(A[41]))
    assert bigger(suffix(mul(994,x)),suffix(add(*(mul(t,v)for t,v in zip(l,w)))))
    return suffix(x),suffix(y)

def pairs(A,G,H,B):
    retained=targets(A,G,H)
    extra=redundant(A,G,H)
    assert extra not in retained
    retained[extra]=2
    U,t=stationary(z,2)
    assert graph(star)==(t,{e:a for e,a in U.items()if e!=(1,3)})
    counts=[];simple=[];mix=[]
    for k in range(8):
        s,V,w,wall=direction(k)
        assert s>0 and min(V.values())>=0 and 1-q<=w<=2*q
        P=sorted(joined(U,V))
        counts.append(len(P))
        n=0
        for a,b in P:
            if any(bigger(a,t)or bigger(b,t)for t in B):n+=1
            elif (a,b)in retained:
                assert k==retained.pop((a,b))
            else:mix.append((a,b))
        simple.append(n)
        print('Chord index',k,'maximal charge',s,'t',w,'binding',wall,'pairs',len(P),'simple',n)
    assert counts==[36,30,23,27,69,13,12,12]and not retained
    assert sum(simple)==196 and len(mix)==19
    print('Pairs',sum(counts),'simple',sum(simple),'averages',len(mix),'redundant 1, retained 6.')
    return mix

def tasks():
    A,G,H,B=data()
    todo=[(q,q)for q in singles(B)]+pairs(A,G,H,B)
    assert len(todo)==91
    return B,todo

def check(B,todo,cert):
    sums=Counter()
    for (x,y),(mix,wt) in zip(todo,cert,strict=True):
        a,=witness([wt])
        assert 0<=a<=1
        left=add(mul(1-a,x),mul(a,y))
        right=(z,)*7
        total=z
        for j,t in mix:
            assert type(j)is int and 0<=j<len(B)
            b,=witness([t])
            assert b>0
            total+=b
            right=add(right,mul(b,B[j]))
        assert total==1 and bigger(left,right)
        sums[len(mix)]+=1
    print('Dominance certificates',len(todo),'support sizes',dict(sums))

if __name__=='__main__':
    B,todo=tasks()
    check(B,todo,json.loads((ROOT/'chord.json').read_text(encoding='ascii')))
    print('PASS. The one-chord envelope agrees with the 102-function candidate.')
