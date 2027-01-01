"""Exact labelled count from seven_candidates.cpp. Python 3.11+, standard library.

Usage: python -B -S count_seven.py CANDIDATES [new-file-for-all-laws].
With the second argument the file is created exclusively; it has one law per
line. Each row gives x,y, the seven masses, then the seven tree edge masks
in the order of the masses. A quadratic value a:b:d denotes (a+b*r)/d.
Bit order from least significant: first block, second block (nine edges
each in table order), then external 47 and 06. The masks are hexadecimal.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import re
import sys
from seven_witness import Q, z, r, q, alpha, L, R, es, table, check_equations

if not __debug__:
    raise RuntimeError("Enable assertions.")

edges = [(block[i], block[j]) for block in (L, R) for i, j in es]+[(4,7),(0,6)]


def spanning(ids):
    part = list(range(11))
    for j in ids:
        a, b = edges[j]
        h, k = part[a], part[b]
        if h == k:
            return False
        part = [h if v == k else v for v in part]
    return True


trees = [sum(1 << i for i in ids) for ids in combinations(range(20), 10)
         if spanning(ids)]
assert len(trees) == 14184
all_trees = (1 << len(trees))-1
contains = [sum(1 << j for j, t in enumerate(trees) if t >> i & 1) for i in range(20)]


def ratio(a, b, c, d):
    # (a + b*r)/(20*(c + d*r)), with positive real denominator.
    n = 20*(c*c-2*d*d)
    u, v = a*c-2*b*d, b*c-a*d
    g = gcd(u, v, n)*(-1 if n < 0 else 1)
    return u//g, v//g, n//g


@lru_cache(None)
def number(t):
    a,b,d = t
    assert d > 0
    return Q(Fraction(a,d),Fraction(b,d))


def read(path):
    lines = set()
    count = 0
    with path.open(encoding='ascii') as f:
        for line in f:
            pairs = [tuple(map(int, t)) for t in re.findall(r'\((-?\d+),(-?\d+)\)', line)]
            assert len(pairs) == 10
            c,d = pairs[0]
            x,y,*m = [number(ratio(a,b,c,d)) for a,b in pairs[1:]]
            lines.add((x,y,tuple(sorted(m))))
            count += 1
    assert (count,len(lines)) == (29168,325)
    return sorted(lines)


def fmt(a):
    d = lcm(a.a.denominator, a.b.denominator)
    return f'{int(a.a*d)}:{int(a.b*d)}:{d}'


def count_laws(x, y, m, supports, output):
    assert min(x,y)>=0 and x+y>0 and min(m)>0 and sum(m)==alpha
    a=(3-2*r)*x+(4-3*r)*y
    assert -q*q<a<q*q
    check_equations(x,y)
    marginal = sum(table(x,y),())+(x,y)
    subsums = [z]
    for v in m:
        subsums.extend([w+v for w in subsums])
    options = []
    for j,t in enumerate(marginal):
        masks = [i for i,s in enumerate(subsums) if s == t]
        assert masks
        options.append((len(masks), j, masks))
    # Each edge chooses its subset of atoms. For each atom keep precisely
    # the possible trees consistent with all previous choices.
    plans = []
    for _,j,masks in sorted(options):
        yes,no = contains[j], all_trees ^ contains[j]
        plans.append([tuple(yes if mask>>k & 1 else no for k in range(7)) for mask in masks])
    equal = [j for j in range(6) if m[j] == m[j+1]]
    prefix = ' '.join(map(fmt,(x,y)+m))+' ' if output else ''

    def enumerate_rows(j, alive):
        if j == 20:
            assert all(v.bit_count()==1 for v in alive)
            ids = tuple(v.bit_length()-1 for v in alive)
            assert len(set(ids))==7
            if any(ids[h]>ids[h+1] for h in equal):
                return 0
            key = tuple(sorted(ids))
            assert key not in supports
            supports.add(key)
            if output:
                output.write(prefix+' '.join(f'{trees[h]:05x}' for h in ids)+'\n')
            return 1
        n = 0
        for keep in plans[j]:
            nxt = tuple(a & b for a,b in zip(alive,keep))
            if all(nxt):
                n += enumerate_rows(j+1,nxt)
        return n
    return enumerate_rows(0,(all_trees,)*7)


def main():
    candidates = read(Path(sys.argv[1]))
    output = Path(sys.argv[2]).open('x',encoding='ascii',newline='\n') if len(sys.argv)>2 else None
    counts, mass_counts, supports, multisets = Counter(), Counter(), set(), set()
    for x,y,m in candidates:
        n = count_laws(x, y, m, supports, output)
        if n:
            counts[x,y]+=n
            mass_counts[x,y]+=1
            multisets.add(m)
    if output:
        output.close()
    by_external = Counter()
    print('x y mass-multisets laws')
    for (x,y),n in sorted(counts.items()):
        by_external[x>0,y>0]+=n
        print(fmt(x), fmt(y), mass_counts[x,y], n)
    assert len(counts)==22 and sum(counts.values())==len(supports)==16116
    assert len(multisets)==198 and sum(mass_counts.values())==213
    assert by_external == {(False,True):8678,(True,False):2128,(True,True):5310}
    assert min(map(sum,counts))==(14-9*r)/170 and max(map(sum,counts))==r/5
    print('PASS 16116 labelled laws and supports. 22 pressure pairs, 198 mass multisets.')


if __name__ == '__main__':
    main()
