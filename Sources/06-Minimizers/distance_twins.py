"""Two nonisometric minimizing terminal sets with matching distance data.
Only integer arithmetic, the local quadratic class and the 98 base rows.
No chart atlas, equilibrium enumeration or optimizer.
"""
from itertools import combinations
from pathlib import Path
from localbase.quadratic import R,r,q,u
if not __debug__:raise RuntimeError('Enable assertions')
z=R();o=R(1)
W=((o,z),(u,u),(z,o),(-u,u),(-o,z),(-u,-u),(z,-o),(u,-u))
pairs=tuple(combinations(range(8),2))
def add(*U):return tuple(map(sum,zip(*U)))
def mul(s,v):return tuple(s*t for t in v)
def sub(x,y):return add(x,mul(-1,y))
def dot(x,y):return sum((a*b for a,b in zip(x,y)),z)
def norm(p):
    a,b=sorted(map(abs,p))
    return b+q*a
def travel(p,i,l):return add(p,mul(l,W[i]))
def pose(x,other):
    t,a,b,c=x
    s=t+a+b
    d=(4-r)*s/14
    def i(y):return d/2+r*y/4
    def j(y):return (2+r)*y/4-(2+3*r)*s/28
    def k(y):return (10+r)*s/28-(2+r)*y/4
    h,g=(a,t)if other else (t,a)
    L=(i(h),b-d,i(b),b-d,i(g))
    F=(d,a-d,j(h),k(g),d,c-d,j(g),k(h))
    P=[(z,z)]
    for v,l in zip([6,7,6,7,6],L):P.append(travel(P[-1],v,l))
    V=[travel(P[n],v,l)for n,v,l in zip([0,0,1,3,5,5,4,2],[0,3,4,4,4,7,0,0],F)]
    return V,L+F
def poly(*F):
    ans={():o}
    for f in F:
        new={}
        for v,t in ans.items():
            for j,w in enumerate(f):
                k=tuple(sorted(v+(j,)))
                new[k]=new.get(k,z)+t*w
        ans=new
    return ans
def energy(A):
    out={}
    for i in range(8):
        row=[v for e,v in A.items()if i in e]
        for v in row:
            for k,t in poly(add(*row),v,v).items():out[k]=out.get(k,z)+t
    return out
def tree(x):t,a,b,c=x;return (t,a,a,b,b,b,c)
def verify():
    A=[tuple(R(*map(int,x.split(':')))for x in ln.split())for ln in
        (Path(__file__).resolve().parent/'rowsd5.dat').read_text(encoding='ascii').splitlines()]
    assert len(A)==98
    U=(o,o,4-2*r,4-2*r)
    M=(o,(6-r)/4,(13-2*r)/8,(13-2*r)/8)
    v=(23-3*r)/14
    Z=[(o,)*4,U,M,(o,v,v,v),(z,z,z,o)]
    X=add(*Z)
    I=[tuple(R(int(i==j))for i in range(4))for j in range(4)]
    for x in Z:
        y=tree(x)
        assert min(dot(f,y)for f in A)==dot(A[0],y)
        for j in (0,1):
            V,L=pose(x,j)
            assert min(L)>=0 and sum(L)==dot(A[0],y)
            if x!=Z[-1]:assert min(L)>0
            assert sorted(L)==sorted(pose(x,1-j)[1])
    forms=[]
    for j in (0,1):
        Y=[pose(x,j)[0]for x in Z+I]
        y0=pose(X,j)[0]
        G={}
        for e in pairs:
            a,b=e
            p=sub(y0[a],y0[b])
            def h(k):
                x,y=W[k]
                return x-q*y,y+q*x
            k=next(k for k in range(8)if dot(h(k),p)==norm(p))
            g=[dot(h(k),sub(v[a],v[b]))for v in Y]
            assert g[:5]==[norm(sub(v[a],v[b]))for v in Y[:5]]
            G[e]=tuple(g[5:])
        forms.append(G)
        # Maximum step along each path in the following prescribed tree
        # is a lower bound on every direct demand.
        edges=[(0,2),(0,1),(4,6),(2,3),(3,4),(0,7),(4,5)]
        if j:edges[0],edges[2]=edges[2],edges[0]
        labels=list(range(8));H={}
        for n,(a,b)in enumerate(edges):
            c,d=labels[a],labels[b]
            assert c!=d
            for p,s in pairs:
                if {labels[p],labels[s]}=={c,d}:H[p,s]=n
            labels=[c if y==d else y for y in labels]
        for x in Z:
            y=tree(x)
            assert all(dot(G[e],x)==y[n]for n,e in enumerate(edges))
            assert all(dot(G[e],x)>=y[H[e]]for e in pairs)
    F,G=forms
    assert sorted(F.values())==sorted(G.values())
    changed={(0,2),(4,6),(0,3),(4,7)}
    assert {e for e in pairs if F[e]!=G[e]}==changed
    assert F[0,2]==G[4,6]==I[0] and F[4,6]==G[0,2]==I[1]
    assert F[0,3]==G[4,7]==(u,z,(3*r-2)/2,z)
    assert F[4,7]==G[0,3]==(z,u,(3*r-2)/2,z)
    def row(F,i):return add(*(v for e,v in F.items()if i in e))
    assert [row(F,i)for i in range(8)]==[row(G,j)for j in (4,1,6,7,0,5,2,3)]
    p,y=energy(F),energy(G)
    target=poly(sub(I[1],I[0]),sub(I[3],I[1]),(-(4-r),-(4-r),52+15*r,z))
    assert all(7*(y[k]-t)==target[k]for k,t in p.items())
    print('PASS. Five rays, both networks, full distance data and cubic separation.')
if __name__=='__main__':verify()
