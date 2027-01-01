"""Five sites with a shortest cross next to a trivalent junction.

This exhausts the 15 labeled binary topologies with a fixed exact
dual certificate.  The arithmetic is shared with network_check.py.
"""
from itertools import combinations
from network_check import Q, V, zero, one, two, r, u, q, half, O, north, east

if not __debug__:
    raise RuntimeError("Enable assertions")

P = [-east,north,east+V(u,u),east+V(u,-u),-north]
assert len(set(P))==5
edges = [(O,P[0]),(O,P[1]),(O,P[4]),(O,east),(east,P[2]),(east,P[3])]
assert all((x-y).norm()==one for x,y in edges)

def reflect(A):
    return [V(A[i].x,-A[i].y) for i in [0,4,3,2,1]]

A = [V(-one,-q*q),V(q,one),V(q,one),V(two-r,-two*q),V(-q,-one)]
B = [V(-one,-q),V(zero,two*q),V(two*q,two-r),V(one,-q),V(-two*q,r-two)]
C = [V(-one,zero),V(-half,r-half),east,east,V(-half,half-r)]
pairs=list(combinations(range(5),2))
trees={(a,b)for a,b in combinations(pairs,2)if set(a).isdisjoint(b)}
assert len(trees)==15
remaining=trees.copy()
for f,price in zip([A,B,C,reflect(A),reflect(B)],
                   [Q(6),two+Q(3)*r,two+Q(3)*r,Q(6),two+Q(3)*r],strict=True):
    assert sum(f,O)==O and all(not one<t.dual()for t in f)
    assert sum((t.dot(p) for t,p in zip(f,P,strict=True)),zero)==price
    assert not price<Q(6)
    allowed={(i,j)for i,j in pairs if not one<(f[i]+f[j]).dual()}
    remaining={k for k in remaining if not all(a in allowed for a in k)}
    print("Allowed pairs:",sorted(allowed),"remaining trees:",len(remaining))
assert not remaining
print("Cross of cost six; all 15 binary topologies certified.")
