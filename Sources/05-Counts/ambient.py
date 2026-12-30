"""Independent geometric recognition and tests for small examples.

Use lists of distinct points in Q(sqrt(2))^2. Coordinates are integers,
fractions.Fraction or K(a,b) for a+b sqrt(2). Standard library only.
"""
from collections import Counter,defaultdict
from itertools import combinations,product
from functools import total_ordering
from fractions import Fraction as F
from dataclasses import dataclass

if not __debug__:raise SystemExit("Enable assertions")

@total_ordering
@dataclass(frozen=True, eq=False)
class K:
    a: int
    b: int = 0

    def __repr__(self):
        return f"({self.a},{self.b})"

    @classmethod
    def asK(cls, v):
        return v if isinstance(v, K) else cls(v)

    def __hash__(self):
        return hash((self.a, self.b)) if self.b else hash(self.a)

    def __add__(self, other):
        o = K.asK(other)
        return K(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return K(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        o = K.asK(other)
        return K(self.a*o.a + 2*self.b*o.b, self.a*o.b + self.b*o.a)

    __rmul__ = __mul__

    def __truediv__(self, n):
        assert isinstance(n, int) and n
        return K(F(self.a, n), F(self.b, n))

    def __eq__(self, other):
        o = K.asK(other)
        return self.a == o.a and self.b == o.b

    def __lt__(self, other):
        d = self - other
        if d.b == 0:
            return d.a < 0
        if d.b > 0:
            return d.a < 0 and d.a*d.a > 2*d.b*d.b
        return d.a <= 0 or d.a*d.a < 2*d.b*d.b

    def __abs__(self):
        return -self if self < 0 else self

r = K(0, 1)
u, q = r/2, r-1
half = F(1, 2)
alpha = (7+r)/10

def plus(v, w):
    return tuple(x+y for x, y in zip(v, w))

def minus(v, w):
    return tuple(x-y for x, y in zip(v, w))

def sc(t, v):
    return tuple(t*x for x in v)

def N(v):
    x, y = sorted(map(abs, v))
    return y+q*x

def det(v, w):
    return v[0]*w[1] - v[1]*w[0]

def transform(v, angle, reflected=False):
    x, y = v
    if reflected:
        x = -x
    for _ in range(angle):
        x, y = u*(x-y), u*(x+y)
    return x, y

b, c = (r/4, (2+r)/4), (-(1+r)/4, F(3, 4))
P = [plus(sc(i//2, c), sc(i % 2, b)) for i in range(6)]

D8=tuple(product(range(8),(0,1)))
def orient(A,g):
    return tuple(transform(p,*g) for p in A)
def translate(A,x):
    return tuple(plus(p,x) for p in A)
def local(A,i):
    return tuple(minus(p,A[i]) for p in A)

# Each oriented central edge has two possible blocks.
templates = defaultdict(list)
for angle in D8:
    shape = orient(local(P, 2), angle)
    templates[shape[3]].append(shape)
assert len(templates)==8 and all(len(v)==2 for v in templates.values())


def profiles(S):
    """Threshold distances by Kruskal. Each pair is first joined exactly once."""
    n = len(S)
    assert n >= 2 and len(set(S))==n
    assert all(len(p)==2 for p in S)
    for p in S:
        for x in p:
            z = K.asK(x)
            assert all(isinstance(v,(int,F)) for v in (z.a,z.b))
    pairs = sorted((N(minus(S[i],S[j])),i,j)
                   for i,j in combinations(range(n),2))
    nearest = [None]*n
    B = [[0]*n for _ in S]
    comps = [{i} for i in range(n)]
    profile = Counter()
    for d,i,j in pairs:
        if nearest[i] is None: nearest[i] = d
        if nearest[j] is None: nearest[j] = d
        L,R = comps[i],comps[j]
        if L is R: continue
        for a in L:
            for b in R:
                assert B[a][b]==0
                B[a][b] = B[b][a] = d
        if len(L)<len(R): L,R = R,L
        for x in R: comps[x] = L
        L.update(R)
        profile[d]+=1
    assert sum(profile.values())==n-1 and min(nearest)>0
    mutual = [(d,i,j)for d,i,j in pairs if nearest[i]==d==nearest[j]]
    return B,profile,mutual


def generate(S,B,edges):
    """Generate using the ordered central edge, never the end vertices."""
    by_point = {x:i for i,x in enumerate(S)}
    scaled = {}
    result = []
    for d,i,j in edges:
        if d not in scaled:
            scaled[d] = {sc(d,e):tuple(tuple(sc(d,v) for v in V)for V in forms)
                         for e,forms in templates.items()}
        for form in scaled[d].get(minus(S[j],S[i]),()):
            sites = tuple(by_point.get(plus(S[i],x)) for x in form)
            if None in sites: continue
            assert sites[2:4]==(i,j)
            if all(B[a][b]==d for a,b in combinations(sites,2)):
                result.append((d,sites))
    assert len({frozenset(V) for d,V in result})==len(result)
    assert len(result)<=2*(len(S)-1)
    adjacency = defaultdict(set)
    for d,V in result:
        i,j = V[2:4]
        adjacency[i].add(j)
        adjacency[j].add(i)
    for i,A in adjacency.items():
        assert len(A)<=2
        if len(A)==2:
            a,b = A
            assert plus(S[a],S[b])==sc(2,S[i])
    return result


def decompose(S):
    """Return candidate list, then iterator over valid tuples of indices."""
    B,profile,edges = profiles(S)
    C = generate(S,B,edges)
    if any(f%5 for f in profile.values()):return C,iter(())
    quota = {d:f//5 for d,f in profile.items()}
    n = len(S)
    cover = [0]*n
    incident = [0]*n
    groups = Counter()
    for k,(d,V) in enumerate(C):
        groups[d]+=1<<k
        for i in V: cover[i] |= 1<<k
        for i in V[2:4]: incident[i] |= 1<<k

    def visit(chosen,available,components,uncovered,need):
        if not need:
            # Each step joins six distinct components, so n-5s=1 remains.
            assert not uncovered and len(set(components))==1
            assert not any(quota.values())
            yield tuple(chosen)
            return
        if len(uncovered)>6*need or available.bit_count()<need:return
        if any((groups[d]&available).bit_count()<q for d,q in quota.items()):return
        # The branch partitions by the first accepted covering block.
        # If all sites are covered before the last step, continue with
        # the first accepted block among all remaining candidates.
        if uncovered:
            options = min((cover[i]&available for i in uncovered),key=int.bit_count)
        else:
            options = available
        while options:
            bit = options&(-options)
            options ^= bit
            available ^= bit
            k = bit.bit_length()-1
            d,V = C[k]
            pieces = {components[i]for i in V}
            if len(pieces)!=6:continue
            label = min(pieces)
            joined = tuple(label if x in pieces else x for x in components)
            i,j = V[2:4]
            left = available&~(incident[i]|incident[j])
            assert quota[d]>0
            quota[d]-=1
            if not quota[d]:left &= ~groups[d]
            yield from visit(chosen+[k],left,joined,uncovered.difference(V),need-1)
            quota[d]+=1
    return C,visit([],(1<<len(C))-1,tuple(range(n)),set(range(n)),(n-1)//5)


def count(S):
    C,D = decompose(S)
    return sum(1 for _ in D)



def local_tests():
    # Check the contact model and the candidate comparisons by brute force.
    Q=local(P,2)
    assert all((N(minus(P[i],P[j]))==1)==(j-i<=2)
               for i,j in combinations(range(6),2))
    C={x for x in Q if N(x)==1}
    assert C=={b,c,minus(b,c),sc(-1,c)}
    choices=[]
    for j,h in product(range(3),D8):
        U=[x for x in orient(local(P,j),h)if N(x)==1]
        if min(N(minus(x,y)) for x,y in product(C,U))<1:continue
        assert j==0 and set(U)=={minus(c,b),sc(-1,b)}
        choices.append((j,h))
    assert choices==[(0,(3,1))]
    counter=0
    for h in D8:
        W=orient(Q,h)
        centres={Q[2],Q[3],W[2],W[3]}
        if any(x!=y and N(minus(x,y))<1 for x in centres for y in Q+W):
            continue
        if any(sum(N(minus(x,y))<1 for y in V)>1
               for U,V in ((Q,W),(W,Q))for x in U):
            continue
        assert W[3] in (b,sc(-1,b)) and len(set(Q)&set(W))>1
        counter+=1
    assert counter==4 and count(P)==1
    assert count(P[:-1]+[sc(2,P[-1])])==0
    Y=lambda v:det(minus(b,c),v)
    ext=[transform((K(1),K(0)),k) for k in range(8)]
    assert 0<Y(c)==Y(b) and max(map(Y,ext))<2*Y(b)
    for p in (b,c):
        assert all(N(w)<=1 for w in translate(ext,p)if Y(w)<0)
        assert all(Y(minus(p,v))==0 and N(minus(p,v))<=1 for v in (b,c))
    print("Central endpoints and joining comparisons passed")
