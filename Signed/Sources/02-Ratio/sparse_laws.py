"""Independent enumeration of all minimum-support laws on the contact graph.

All weights are multiplied by 20. Candidate columns are atoms of a
distribution. Rows record which atoms contain each edge. At a minimum
the columns are linearly independent after including the constant row:
otherwise one may change the masses until an atom disappears. This
argument applies to real as well as rational or quadratic masses.

This verifier does not use the two end triangles or any input files.
"""
from itertools import product
from fractions import Fraction

EDGES = ('01','02','12','13','23','24','34','35','45')
ROLES = 'AABCACBAA'
TARGET = {'A':(10,0),'B':(5,5),'C':(5,0)}
TOTAL = (14,2)

def is_tree(mask):
    if mask.bit_count() != 5:
        return False
    graph = {i:set() for i in '012345'}
    for k,(a,b) in enumerate(EDGES):
        if mask >> k & 1:
            graph[a].add(b)
            graph[b].add(a)
    seen = {'0'}
    for _ in range(5):
        seen = seen.union(*(graph[v] for v in seen))
    return len(seen) == 6

TREES = {m for m in range(512) if is_tree(m)}

def sign(x):
    a,b = x
    if b == 0:
        return (a>0)-(a<0)
    if b < 0:
        return -sign((-a,-b))
    return 1 if a >= 0 or 2*b*b > a*a else -1

def solve(n,rows):
    # Incidence columns are rational. Eliminate once, with both parts
    # of the right hand side in Q + Q*sqrt(2).
    a = [[Fraction(m>>j & 1) for j in range(n)] +
         [Fraction(u),Fraction(v)] for m,(u,v) in rows]
    rank = 0
    for j in range(n):
        i = next((i for i in range(rank,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[i],a[rank] = a[rank],a[i]
        t = a[rank][j]
        a[rank] = [v/t for v in a[rank]]
        for i in range(len(a)):
            if i != rank and a[i][j]:
                s = a[i][j]
                a[i] = [x-s*y for x,y in zip(a[i],a[rank])]
        rank += 1
    assert all(not any(row[:n]) for row in a[rank:])
    if any(row[-2] or row[-1] for row in a[rank:]):
        return None
    return rank, tuple(sorted(tuple(row[-2:]) for row in a[:rank]))

def designs(n):
    # Pick a row of each type. A permutation of the atoms makes the
    # triple of row bits lexicographically nondecreasing.
    from itertools import combinations_with_replacement
    full = (1<<n)-1
    for words in combinations_with_replacement(range(8),n):
        masks = tuple(sum(((w>>j)&1)<<i for i,w in enumerate(words)) for j in range(3))
        yield [(full,TOTAL),*zip(masks,TARGET.values())]

def masses(n):
    answers = set()
    def extend(rows):
        q = solve(n,rows)
        if q is None:
            return
        rank,m = q
        if rank == n:
            if all(sign(v)>0 for v in m):
                answers.add(m)
            return
        assert len(rows) == rank == 4 and n == 5
        for mask in range(1,(1<<n)-1):
            if any(mask==s for s,_ in rows):
                continue
            for target in TARGET.values():
                z = solve(n,rows+[(mask,target)])
                if z is not None and z[0]==n and all(sign(v)>0 for v in z[1]):
                    answers.add(z[1])
    for rows in designs(n):
        extend(rows)
    return sorted(answers)

def distributions(m):
    n = len(m)
    families = {k:[] for k in TARGET}
    for s in range(1,(1<<n)-1):
        pair = tuple(sum(w[j] for i,w in enumerate(m) if s>>i&1) for j in (0,1))
        for k,t in TARGET.items():
            if pair==t:
                families[k].append(s)
    for rows in product(*(families[k] for k in ROLES)):
        trees = [sum((s>>i&1)<<j for j,s in enumerate(rows)) for i in range(n)]
        if len(set(trees))==n and all(t in TREES for t in trees):
            yield tuple(sorted(zip(trees,m)))

def proof_table():
    def entry(w,*e):
        tree = sum(1<<EDGES.index(a) for a in e)
        assert tree in TREES
        return tree,w
    result=set()
    for a,b in product([0,1],repeat=2):
        left,right = ['01','02'],['35','45']
        L,R = left[a],right[b]
        U,V = left[1-a],right[1-b]
        law = tuple(sorted([
            entry((6,-2),'01','02','23','35','45'),
            entry((3,-1),L,'13','23','24',R),
            entry((1,3),L,'12','23','34',R),
            entry((2,1),U,'12','13','34',V),
            entry((2,1),U,'12','24','34',V)]))
        assert tuple(sum(w[k] for _,w in law)for k in (0,1)) == TOTAL
        for i,role in enumerate(ROLES):
            pair = tuple(sum(w[k] for t,w in law if t>>i&1)for k in (0,1))
            assert pair == TARGET[role]
        result.add(law)
    return result

def main():
    assert __debug__ and len(TREES)==55
    target = proof_table()
    assert len(target)==4
    for n in range(1,6):
        M=masses(n)
        out={measure for m in M for measure in distributions(m)}
        assert out == (target if n==5 else set())
        print('support',n,'mass patterns tested',len(M),'laws',len(out))
    print('PASS all four labelled minimum laws on 55 contact trees')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
