"""Exact checks for the chain in the cardinality lower bound.

Run with assertions enabled beside network_check.py. The text proves
the all-size and neighbourhood arguments; this checks the local identities
and the chains through eight blocks using the actual terminal distances,
then verifies radius formulae on chains up to eleven blocks per part.
"""
from fractions import Fraction
from itertools import combinations
from network_check import (
    Q, V, one, two, zero, O, r, q, u, b, c, p, nodes, half, block, options,
)

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

d = b-c*two
f, g = V(one, q), V(one, -q)
assert f.dot(b) == u and -f.dot(c) == one-u
assert g.dot(b) == zero and g.dot(d) == d.norm() == two*r-one
h = d*(Q(3)*half)-b
assert g.dot(h) == h.norm()  # For s>3 add positive multiples of d.


def strip(s, model):
    return {x-c*two+d*Q(i) for x in model for i in range(s)}


def forced(s):
    rows = [block(i, -2*i) for i in range(s)]
    sites = frozenset().union(*rows)
    assert len(sites) == 5*s+1
    for i, row in enumerate(rows):
        z = i, 1-2*i
        choices = {B for B in options(*z) if B <= sites}
        choices = {B for B in choices if all(len(B & A)<=1 for A in rows[:i])}
        assert choices == {row}


def ranks(points):
    edges = sorted(((a-b).norm(), i, j)
                   for (i,a),(j,b) in combinations(enumerate(points),2))
    parent = list(range(len(points)))
    def root(i):
        while parent[i]!=i:
            i = parent[i]
        return i
    result = []
    for length,i,j in edges:
        a,b = root(i),root(j)
        if a!=b:
            parent[b] = a
            result.append(length)
    return result


def test(j, k):
    n, t, anchor = j+k, Q(Fraction(1,64)), d*Q(j)
    left = strip(j,p)
    right = strip(k,p)
    contacts = {(x-anchor,y) for x in left if x!=anchor
                for y in right if y!=O and (x-anchor-y).norm()==one}
    assert contacts == {(-b,-c),(c,b)}
    P = left | {anchor+y*(one+t) for y in right}
    assert len(P) == 5*n+1
    costs = ranks(P)
    assert costs == [one]*(5*j)+[one+(one-u)*t,one+u*t]+[one+t]*(5*k-2)
    assert Q(5)*(Q(n)+Q(k)*t)-sum(costs,zero) == t
    source = strip(j,p+nodes)
    end = strip(k,p+nodes)
    X = source | {anchor+y*(one+t) for y in end}
    W = strip(n,p+nodes)
    def width(S):
        return max(map(g.dot,S))-min(map(g.dot,S))
    assert width(X)-width(W)==Q(k)*t*d.norm()
    # Target with the bottleneck condition.
    T = d*(Q(k)*half*t)
    assert max((y*t-T).norm() for y in end) == t*max(Q(k)*half*d.norm(),weight(k))


tau, nu, sigma = two-u, one-u, d.norm()
facets = [g, V(q,-one), V(-q,-one), -f]
facets += [-v for v in facets]
def weight(k):
    return Q(k)*tau*half+u


def ratio(x,y):
    z = Q(y.a,-y.b)
    w = (y*z).a
    a = x*z
    return Q(Fraction(a.a,w),Fraction(a.b,w))


def centre(h, R):
    # Two active constraints determine a vertex of the optimal centre set.
    for i,j in combinations(range(8),2):
        a,b = facets[i],facets[j]
        e = a.det(b)
        if e == zero:
            continue
        x = ratio(b.y*(h[i]-R)-a.y*(h[j]-R),e)
        y = ratio(a.x*(h[j]-R)-b.x*(h[i]-R),e)
        z = V(x,y)
        if max(l-f.dot(z) for l,f in zip(h,facets)) == R:
            return z
    raise AssertionError("no centre")


def envelope(j,k,x):
    J,K = Q(j),Q(k)
    y = one-x
    M,m = max(J*x,K*y),max(x,y)
    P = max((J*tau+u)*x,(K*tau+u)*y)
    h = [sigma*M,P,m,zero,zero,u*m,m,tau*M]
    A,B = h[0]*half,(P+u*m)*half
    T = [q*h[i]+nu*(h[i-3]+h[(i+3)%8]) for i in range(8)]
    assert T[5] == nu*(sigma*M+two*m)
    assert max(T[6],T[1],B)==B
    assert max(T[2],T[3],T[7],T[5])==T[5]
    assert max(T[4],T[0])==T[0] and not two*nu*A+q*T[5]<T[0]
    return h, max(A,B,T[5])


def motion(j,k):
    J,K = Q(j),Q(k)
    C = weight(j)
    if j>=3:
        x = ratio(K,J+K)
        result = J*x*sigma*half
    else:
        pieces = [ratio(K*sigma,K*sigma+two*C),
                  ratio(K*tau+u,(J+K)*tau+two*u),
                  ratio(nu*K*sigma,C+nu*(K*sigma-two))]
        winner = 2 if j==1 and k>=7 else (0 if j==2 and k>=4 else 1)
        x = max(pieces)
        assert x == pieces[winner] and pieces.count(x)==1
        result = C*x
    h,R = envelope(j,k,x)
    assert R == result
    z = centre(h,R)
    leaves = [(d*Q(s)-w)*e for s,e in ((j,x),(k,one-x)) for w in (O,b)]
    leaves += [b*x,b*(one-x)]
    S = {p*e for s,e in ((j,x),(k,one-x)) for p in strip(s,model)}
    assert [max(f.dot(p) for p in S) for f in facets] == h
    for f0 in facets[:3]+facets[4:6]:
        assert max(f0.dot(p) for p in leaves) == h[facets.index(f0)]
    assert max((p-z).norm() for p in leaves) == R
    for point in (zero, half, one, ratio(K,J+K)):
        assert not envelope(j,k,point)[1] < R


if __name__ == '__main__':
    model = p+nodes
    for i,f0 in enumerate(facets):
        assert f0*q+(facets[i-3]+facets[(i+3)%8])*nu == O
    tests = 0
    for n in range(2,9):
        forced(n)
        for j in range(1,n):
            test(j,n-j)
            tests += 1
    print("PASS chain contacts, MST levels, widths and motions", tests)
    counts = 0
    for k in range(1,12):
        for j in range(1,k+1):
            motion(j,k)
            counts += 1
    print("PASS enclosing radii, visible leaves and centres", counts)
