"""Sharp examples and an independent exact small-instance search.

This checker builds equality sets explicitly. It counts all trees on
small examples using the separate central-edge algorithm in the ambient
plane. The geometric search does not use either transfer calculation.
"""
from itertools import product, combinations
import ambient as g
from ambient import count
import arrays


def lattice(x,y):
    assert (x-y+1)%2==0
    i=(x-y+1)//2
    return g.plus(g.sc(i,g.b),g.sc(y,g.c))


def block(a,h,e):
    assert (a-h)%2==0 and e in (-1,1)
    return frozenset((a+dx,h+dy)for dx,dy in
                 ((-2,-e),(-1,0),(0,-1),(0,1),(1,0),(2,e)))


def check(D):
    parts=[]
    for b in D:
        L=block(*b)
        hit=[T for T in parts if L&T]
        assert all(len(L&T)==1 for T in hit)
        parts=[T for T in parts if not L&T]+[L.union(*hit)]
    W,=parts
    assert len(W)==5*len(D)+1
    return W


def base(k):
    # Return a list of distinct decompositions sharing the same set.
    if k==2:
        return [((0,0,-1),(0,2,-1))]
    assert k in (7,9)
    result=[]
    for e,f,t in product((-1,1),repeat=3):
        if f==1 and (e==1 or t==1):continue
        fixed=((0,0,-1),(0,2,-1),(4,4,1),(8,0,1))
        if k==7:
            if t==1:continue
        else:
            fixed+=((12,2,-1),(12,4,-1))
        result.append(fixed+((4,0,e),(6,2,f),(8,4,t)))
    return result


def attach(A,B):
    # Last tips of A lie at heights h-1,h+1 (h=0 or 2). Join A by
    # either sign to a column pair, or at h=2 to a second 9-block set.
    X=max(x for x,y,e in A[0])
    ys=sorted(y for x,y in check(A[0]) if x==X+2)
    h=sum(ys)//2
    assert h in (0,2) and ys==[h-1,h+1]
    def shift(b):
        x,y,e=b
        if h==0:
            assert len(B[0])==2
            e=-e
        return x+X+8,y,e
    return [D+((X+4,h,s),)+tuple(map(shift,C))
            for D,C,s in product(A,B,(-1,1))]


def tail(A):
    X=max(x for x,y,e in A[0])
    Y={y for x,y in check(A[0])if x==X+2}
    e=1 if -1 in Y else -1
    assert -e in Y
    return [D+((X+4,0,e),) for D in A]


def witnesses(s,w):
    assert s>0 and 2<=w<=7
    if w<=3 or s==1:return [tuple((4*i,0,(-1)**i)for i in range(s))]
    if w>=6 and s%3==0 and s>=9:
        A=base(9)
    elif w>=6 and s%3==1 and s>=7:
        A=base(7) if s<19 else attach(base(9),base(9))
    else:
        A=base(2)
    while len(A[0])+3<=s:A=attach(A,base(2))
    while len(A[0])<s:A=tail(A)
    return A


def maximum(s,w):
    if s==1 or w<=3:return 1
    starts=[(2,1),(3,1),(4,1)]
    if w>=6:starts.extend([(7,3),(9,5),(19,50)])
    return max(v<<((s-k)//3)for k,v in starts if s>=k and (s-k)%3==0)



def fib(n):
    a,b=0,1
    for j in range(n):
        a,b=b,a+b
    return a


def diag(s):
    # Coordinates of centres are (x,z), so the second argument passed
    # to block() must be y=z-x. Terminals have z=x+y odd.
    if s<=4:
        return [tuple((0,2*i,-1)for i in range(s))]
    t=(s-3)//2
    fixed=[(-2*t,0,1),(4,2,-1),(4,4,-1)]
    fixed+=[(-4*k,-4,-1) for k in range(1,(t+1)//2+1)]
    fixed+=[(-4*k,4,-1) for k in range(t//2)]
    if s%2==0:fixed.append((8,4,-1))
    A=[]
    for seq in product((-1,1),repeat=t):
        if any(e==f==-1 for e,f in zip(seq,seq[1:])):continue
        C=fixed+[(-2*i,0,e)for i,e in enumerate(seq)]
        A.append(tuple((x,z-x,e)for x,z,e in C))
    return A


def diag12(t):
    fixed=[(-4,-2,1),(-2,-2,-1),(4,6,-1)]
    fixed+=[(4*k,-4,-1) for k in range((t+1)//2)]
    fixed+=[(4*k,4,-1) for k in range(1,t//2+1)]
    if t%2:
        fixed+=[(2*t+2,4,-1),(2*t+2,0,1)]
    else:
        fixed+=[(2*t+4,2,-1),(2*t+4,4,-1)]
    A=[]
    for seq in product((-1,1),repeat=t):
        if any(e==f==-1 for e,f in zip(seq,seq[1:])):continue
        for b in (-1,1):
            D=fixed+[(0,2,b)]+[(2*i,0,e)for i,e in enumerate(seq,1)]
            A.append(tuple((x,z-x,e)for x,z,e in D))
    return A


def rectangle(N,K,U):
    D=[]
    for j in range(K):
        for i in range(N):
            e=-1 if U[i]&(1<<j)else 1
            D.append((4*i+2*j,6*i,e))
    for j in range(K-1):
        if j%2==0:
            D.append((2*j-2,-4,-1))
        else:
            D.append((4*(N-1)+2*j+4,6*(N-1)+4,-1))
    return tuple((x,z-x,e)for x,z,e in D)


def main():
    g.local_tests()
    for w in (2,4,6):
        exact=[]
        for s in range(1,23):
            family=witnesses(s,w)
            W=check(family[0])
            assert max(y for x,y in W)-min(y for x,y in W)<=w
            assert all(len(T)==s and W==check(T) for T in family)
            assert len(set(map(frozenset,family)))==len(family)==maximum(s,w)
            if s<=10 or w==6 and s in (13,16,19,22):
                n=count([lattice(x,y)for x,y in sorted(W)])
                assert n==len(family)
                exact.append((s,n))
        print("span",w,"all families verified for s=1..22")
        print("ambient count",exact)
    exact=[]
    for s in range(1,26):
        family=diag(s)
        W=check(family[0])
        assert max(x+y for x,y in W)-min(x+y for x,y in W)<=10
        assert all(len(T)==s and W==check(T)for T in family)
        assert len(set(map(frozenset,family)))==len(family)==fib((s+1)//2)
        if s<=14 or s in (17,18,23,24):
            n=count([lattice(x,y)for x,y in sorted(W)])
            assert n==len(family)
            exact.append((s,n))
    print("diagonal span 10 families verified for s=1..25")
    print("ambient count",exact)
    exact=[]
    for t in range(1,12):
        s=2*t+6
        family=diag12(t)
        W=check(family[0])
        assert max(x+y for x,y in W)-min(x+y for x,y in W)<=12
        assert all(len(T)==s and W==check(T)for T in family)
        assert len(set(map(frozenset,family)))==len(family)==2*fib(t+2)
        n=count([lattice(x,y)for x,y in sorted(W)])
        assert n==len(family)
        exact.append((s,n))
    print("diagonal span 12 even families verified for s=8,10,...,28")
    print("ambient count",exact)
    for n,kmax in ((2,9),(3,6),(4,5)):
        pairs=[]
        for k in range(3,kmax+1):
            A=rectangle(n,k,[0]*n)
            W=check(A)
            assert len(W)==5*((n+1)*k-1)+1
            cnt=count([lattice(x,y)for x,y in sorted(W)])
            assert cnt==arrays.count(n,k)
            pairs.append((k,cnt))
        print("rectangle width",n,"ambient counts",pairs)
    print("EXAMPLES PASS")


if __name__=="__main__":
    if not __debug__:raise SystemExit("Enable assertions")
    main()
