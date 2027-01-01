"""Exact local tests for free displacement. Pairs are coordinates in the b-axis frame."""
from itertools import product,combinations
from functools import cache
from assembly_check import zero, one, r, u
O = (zero, zero)
tau=r-one/2
t=2-r
P=[(i*one+j*one/2,j*tau) for j in range(3)for i in range(2)]
def add(x,y): return x[0]+y[0],x[1]+y[1]
def sub(x,y): return x[0]-y[0],x[1]-y[1]
def sc(d,x): return d*x[0], d*x[1]
def dot(x,y):return x[0]*y[0]+x[1]*y[1]
def R(k,x):
    a,b=x
    if k>=8:b=-b
    for _ in range(k%8):a,b=u*(a-b),u*(a+b)
    return (a,b)
def tr(k,base=O,l=one):return [add(base,sc(l,R(k,x)))for x in P]
def H(x):return u*(x[0]+x[1])
def D(x):return R(9,x)
def J(x):return (-x[1],-x[0])
N0=[R(k,(one,zero))for k in range(8)]
@cache
def N(x):return max(dot(x,d)for d in N0)
def active(x):return [d for d in N0 if dot(x,d)==N(x)]
def join(A,B):return list(dict.fromkeys(A+B))
A=P
B=tr(12,A[4])
C=tr(5,O,t)
L=tr(13,C[1],t)
M=tr(1,L[2],t)
a=B[2]
e=L[5]
large=join(A,B)
small=join(join(C,L),M)
V=join(large,small)
def f(z):return add(e,sc(t,D(sub(z,a))))
def shifted(U):return list(map(f,U))
def reflect_center(z):return add(e,J(sub(z,e)))

def least(U,W):
    return min(N(sub(x,y))for x,y in product(U,W)if x!=y)

def local_distances():
    assert len(large)==11 and len(small)==16 and len(V)==26
    assert set(large)&set(small)=={O}
    assert set(V)&set(shifted(V))=={e}
    assert e==(-2*one,8-6*r) and a==(one/2,3*tau)
    assert f(a)==e
    assert least(large,large)==one and least(small,small)==t
    for H0,m,n in [(large[1:],5-2*r,9-4*r),(small,t,2*t)]:
        assert least(H0,shifted(large))==m and least(H0,shifted(small))==n
    assert least(large[1:],small[1:])==one
    assert {(x,y)for x,y in product(large[1:],small[1:])
        if N(sub(x,y))==one}=={(A[1],C[2]),(B[1],M[5])}
    assert min(x[0] for x in V)==-2*one and max(x[0]for x in V)==2*one
    assert max(f(x)[0] for x in V)<2
    assert -30+18*r+2*t*t< -3
    assert all(f(f(x))==add((-30+18*r,71-51*r),sc(t*t,x))for x in V)
    print('PASS separation table and iterate bounds')

def support_checks():
    # M in this script denotes the block called T in the text.
    for z,x,y,d,g,beta in [
        (A[4],A[2],B[1],one,(u,-u),1-u),
        (C[1],C[3],L[1],t,(one,zero),1-u),
        (L[2],L[0],M[1],t,(zero,-one),1-u),
        (e,L[3],f(B[4]),t,(u,u),one/2),
        (e,L[3],reflect_center(L[3]),t,(u,u),one/2)]:
        assert N(sub(x,y))==d and active(sub(x,y))==[g]
        assert dot(g,sub(x,z))==d*beta and zero<beta<one
    for x,y,b in [(A[1],C[2],u),(B[1],M[5],2-u)]:
        assert active(sub(x,y))==[(u,u)] and H(x)==b and H(y)==b-1
    assert min(H(sub(x,e))for x in large[1:])==6-5*r/2>one
    assert min(H(sub(x,e))for x in small if x!=e)==t/2
    assert [x for x in V if H(sub(x,e))==t/2]==[L[3]]
    assert min(sub(x,e)[0]for x in V)==zero
    assert min(sub(a,e)[0],H(sub(a,e)))>one/t
    assert all(H(D(x))==x[0] and D(D(x))==x for x in V)
    assert all(H(x)<H(A[5]) and x[0]<A[5][0] for x in V if x!=A[5])
    assert H(A[5])==2+u and A[5][0]==2*one
    assert H(e)+t*(2-a[0])<H(A[5])
    assert all(N(x)==max(H(x),x[0])for x in P)
    print('PASS 5 equal-scale joins, 2 cross constraints, projection and padding')

def covers(U,d,expected):
    sites=set(U)
    blocks={frozenset(tr(g,s,d))for g in range(16)for s in sites}
    blocks={b for b in blocks if b<=sites}
    forced=set()
    for s in sites:
        items=[b for b in blocks if s in b]
        assert items
        if len(items)==1:
            forced.add(items[0])
    count=0
    for choice in combinations(blocks-forced,(len(sites)-1)//5-len(forced)):
        family=forced.union(choice)
        if any(len(b&c)>1 for b,c in combinations(family,2)):continue
        if set.union(set(),*family)==sites:count+=1
    result=(len(sites),len(blocks),len(forced),count)
    print('sites, candidates, forced, covers',result)
    assert result==expected


def radii():
    # The old coordinates of the four junctions are in Section 1.
    q=r-1
    b=(r/4,(2+r)/4)
    c=(-(1+r)/4,3*one/4)
    b1=sc(one/tau,sub(c,sc(one/2,b)))
    assert dot(b,b1)==zero and dot(b,b)==dot(b1,b1)
    j0=(zero,one/2)
    w=(-(2+r)/8,(2+r)/8)
    js=[j0,add(j0,w),sc(2,j0),sc(2,add(j0,w))]
    js[2]=add(js[2],w)
    js=[(dot(x,b)/dot(b,b),dot(x,b1)/dot(b,b)) for x in js]
    assert js==[(one/2,q/2),(3*one/4,(3*r-1)/4),
                (5*one/4,(5*r-3)/4),(3*one/2,(3*r-1)/2)]
    points=set(V)
    for k,x,h in [(0,O,one),(12,A[4],one),(5,O,t),(13,C[1],t),(1,L[2],t)]:
        points.update(add(x,sc(h,R(k,p))) for p in js)
    assert len(points)==46
    # The last arms form the two sides of a V. The other side is reflected.
    assert D(sub(add(C[1],sc(t,R(13,js[3]))),e))==(t/2,q*t/2)
    assert D(sub(L[3],e))[0]==t/2
    assert dot((one,-one),D(sub(B[5],e)))==20-10*r
    assert dot((-one,one),D(sub(C[5],e)))==-14+11*r
    F=((-6-30*r)/7,(-53+29*r)/7)
    assert f(F)==F
    def parity(i,z):
        return D(z) if i%2 else z
    cases=[(1,0,one,one,True)]
    for n in (2,3): # n=2 denotes all even cases, n=3 all odd cases >= 3.
        for i in (0,1):
            m=one if i==0 else t
            last=t if n==2 else t*t
            for a0,h in ((zero,zero),(m,zero),(m,last)):
                cases.append((n,i,a0,h,False))
    for h in (zero,t*t):
        cases.append((3,0,h,h,True))
    count=0
    for n,i,a0,h,final in cases:
        Fn=add(F,sc(h,parity(n-1,sub(e,F))))
        d=t*h
        for network in (False,True):
            if n==1:
                rad,s=(1+3*r)/2,(34-21*r)/2
                assert (20-10*r-s)/r==(-14+11*r+s)/r==rad
            elif n==2:
                rad=s=4*tau-Fn[1]
                assert sub(B[5],Fn)[1]==rad
            else:
                rad=t*(2-Fn[0])-(q*d/2 if network else zero)
                s=rad+(d/2 if network else zero)
                assert (sum(D(sub(A[5],Fn)))-s)/r==rad
            assert zero<q*s<rad and (2+u)/2<rad
            for p in points:
                if final and network and p==e:
                    continue
                z=sub(sc(a0,parity(i,sub(p,F))),sub(Fn,F))
                value=N(sub(parity(n,z),(s,zero)))
                assert not rad<value
                if not network and a0==one and p==A[3]:
                    assert value<rad
                count+=1
    assert count==1377
    print('PASS both sharp radii and',count,'vertex tests')

def extra_labels():
    q=r-1
    assert {p for p in V if not p[1]<4*tau}=={B[4],B[5]}
    assert {p for p in V if not H(p)<4*tau*u}=={B[4],A[5]}
    assert B[4]==(zero,4*tau) and B[5]==(-one,4*tau)
    assert max(p[1] for p in shifted(V))==5*r-6<4*tau
    assert max(H(p) for p in shifted(V))==(-6+3*r)/2<4*tau*u
    assert max(f(f(O))[1],H(f(f(O))))<zero
    assert f(e)[0]==-27+16*r< -2*one
    assert H(A[5])-H(B[4])<one and 2*tau+1>2*one and 3*u>2*one
    G=tr(10)
    assert G[1:3]==[(zero,one),(tau,one/2)] and H(G[2])==one
    assert min(map(H,G[3:]))==1+u
    assert all(p[1]<G[5][1] and H(p)<H(G[5]) for p in G[:5])
    assert all(N(p)==max(p[1],H(p)) for p in G)
    assert {p for p in V if N(sub(p,A[3]))==one}=={A[1],A[2],A[4],A[5]}
    assert sub((5*one/4,(5*r-3)/4),A[3])==sc(one/4,(-one,q))
    for i,v in zip((1,2,4,5),(-q,-one,-one,q)):
        g,=active(sub(A[3],A[i]))
        assert dot(g,(-one,q))==v
    print('PASS larger blocks and extra labels')

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    local_distances()
    support_checks()
    covers(large,one,(11,3,2,1))
    covers(join(small,shifted(large)),t,(26,14,4,1))
    covers(join(small,list(map(reflect_center,small))),t,(31,12,4,1))
    radii()
    extra_labels()
    print('PASS all local tests for free displacement')
if __name__=='__main__':main()
