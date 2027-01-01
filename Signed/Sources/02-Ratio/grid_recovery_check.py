"""Exact identities and deterministic examples for the shifted grid bound.

Use Python 3.10+ with network_check.py in the same directory and
assertions enabled. The expectation and limiting argument for all k
are proved in the paper, not inferred from these examples.
"""
from fractions import Fraction
from itertools import product
from network_check import Q, V, b, c, p, nodes, zero, one, two, half, quarter, r, u, q

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def inv(z):
    return Q(z.a,-z.b)*Q(Fraction(1,z.a*z.a-2*z.b*z.b))


def f(x,y):
    return Q(Fraction(x,y))


def image(X):
    x,y=X
    return (b+c*two)*x+(b-c*two)*y


def rotate(z):
    return V(u*(z.x-z.y),u*(z.x+z.y))


def grid(z):
    first,second=b+c*two,b-c*two
    d=inv(first.det(second))
    return z.det(second)*d,first.det(z)*d


var=(Q(27)+Q(12)*r)*f(1,14)
sites=[grid(rotate(z))for z in p]
joints=[grid(rotate(z))for z in nodes]
edges=[(sites[i],joints[j])for i,j in enumerate((0,0,1,2,3,3))]
edges+=list(zip(joints,joints[1:]))


def identities():
    assert list(map(image,sites))==list(map(rotate,p))
    assert list(map(image,joints))==list(map(rotate,nodes))
    assert max(image(x).norm()for x in product((one,-one),repeat=2))==Q(4)
    o=p[5]*half
    assert o==(nodes[1]+nodes[2])*half
    assert max((x-o).norm()for x in p+nodes)==(two+u)*half
    assert (p[2]-o).norm()==half
    assert var==sum((abs(x-y)for X,Y in edges for x,y in zip(X,Y)),zero)
    table=[(V(zero,one),Q(3)*half,one+two*r),
           (V(u,u),Q(3)*half,Q(4)+r),
           (V(-u,u),(one+r)*half,Q(9)*r-Q(6))]
    steps=[(x-y)for x,y in zip(nodes,nodes[1:])]
    steps.extend(p[i]-nodes[j]for i,j in enumerate((0,0,1,2,3,3)))
    for v,L,T in table:
        assert sum((z.norm()for z in steps if z.det(v)==zero),zero)==L
        assert sum(map(abs,grid(rotate(v))),zero)*Q(7)==T
    z=V(-q*quarter,(one+r)*quarter)
    assert z==nodes[0]+V(-u,u)*(two-r)*quarter
    assert (two-r)*quarter<(nodes[1]-nodes[0]).norm()
    assert min((z-w).norm()for w in p)==(Q(3)*r-two)*quarter
    for x,g in [(b,V(q,one)),(c,V(-q,one)),(b-c,V(one,q))]:
        assert x.norm()==one and g.dot(x)==one and g.dual()==one
        for y in p:
            rotated=V(u*(y.x+y.y),u*(y.y-y.x))
            assert not g.dot(rotated)<zero
    slope=(Q(3)*r-two)*inv(two*var*(Q(10)+u))
    assert f(1,30)<f(33344,10**6)<slope<f(33345,10**6)
    assert Q(331)*r>Q(468)
    print("PASS variation, centred blocks, clearance point, padding and lower slope")


def floor(z):
    lo,hi=-1,1
    while z<Q(lo):
        lo*=2
    while not z<Q(hi):
        hi*=2
    while hi>lo+1:
        mid=(lo+hi)//2
        if z<Q(mid):
            hi=mid
        else:
            lo=mid
    return lo


def shifts(s,i):
    # For a shift t in this coordinate, an index n denotes the
    # centre n+1/2-t. Determine an interval with minimal step count.
    intervals=[(s*X[i],s*Y[i])for X,Y in edges]
    critical={zero,one}
    for X,Y in intervals:
        for z in (X,Y):
            critical.add(-z-Q(floor(-z)))
    ordered=sorted(critical)
    total=zero
    samples=[]
    for l,h in zip(ordered,ordered[1:]):
        t=(l+h)*half
        count=sum(abs(floor(x+t)-floor(y+t))for x,y in intervals)
        total=total+Q(count)*(h-l)
        samples.append((count,l,h))
    assert total==sum((abs(x-y)for x,y in intervals),zero)
    return min(samples)


def crossings(x,y,t):
    lo,hi=sorted((floor(x+t),floor(y+t)))
    if lo==hi:
        return []
    return [(Q(i)-t-x)*inv(y-x)for i in range(lo+1,hi+1)]


def example(k):
    s=Q(k)*inv(two*var)-f(1,100)
    assert s>zero
    a0,x,y=shifts(s,0)
    b0,z,w=shifts(s,1)
    assert 2*(a0+b0)<k
    tx=(x+y)*half
    # Avoid simultaneous events by varying the second shift inside
    # its open optimal interval. Each first event forbids at most one
    # value there, because the interval is shorter than a period.
    for j in range(1,a0+2):
        ty=z+(w-z)*f(j,a0+2)
        if all(set(crossings(X[0]*s,Y[0]*s,tx)).isdisjoint(
                crossings(X[1]*s,Y[1]*s,ty))for X,Y in edges):
            break
    else:
        raise AssertionError("No generic shift")
    T=tx,ty
    adjacency={}
    moves=0
    for X,Y in edges:
        steps=[((e,i),1 if x<y else -1)
               for i,(x,y,t) in enumerate(zip(X,Y,T))
               for e in crossings(x*s,y*s,t)]
        src=tuple(floor(x*s+t)for x,t in zip(X,T))
        adjacency.setdefault(src,set())
        for (e,i),d in sorted(steps):
            assert zero<e<one
            dst=tuple(m+(d if l==i else 0)for l,m in enumerate(src))
            for R in (src,dst):
                for x,y,m,t in zip(X,Y,R,T):
                    error=abs(s*(x+(y-x)*e)-Q(m)-half+t)
                    assert not half<error
            adjacency[src].add(dst)
            adjacency.setdefault(dst,set()).add(src)
            src=dst
            moves+=1
        assert src==tuple(floor(y*s+t)for y,t in zip(Y,T))
    assert moves==a0+b0
    seen={next(iter(adjacency))}
    walk=list(seen)
    doubled={(2*x,2*y)for x,y in adjacency}
    for x in walk:
        for y in sorted(adjacency[x]):
            if y not in seen:
                walk.append(y)
                seen.add(y)
                doubled.add((x[0]+y[0],x[1]+y[1]))
    assert len(seen)==len(adjacency)
    assert len(doubled)==2*len(seen)-1<=k
    assert sum(((x+1,y)in doubled)+((x,y+1)in doubled)
               for x,y in doubled)==len(doubled)-1
    terminals={(x+y+i,2*(x-y)+j)for x,y in doubled
               for i,j in product(range(2),range(3))}
    assert len(terminals)==5*len(doubled)+1
    print("PASS k =",k,"steps",moves,"blocks",len(doubled),"padding",k-len(doubled))


if __name__=="__main__":
    identities()
    for k in [1,2,7,37,80,301,3120]:
        example(k)
