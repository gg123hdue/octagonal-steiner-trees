"""Direct four-terminal proof by support directions, without any regularity hypothesis.
Input contains one integer index (in the sorted list of admissible weights)
for each of the 8^5 normalized pair-support choices in lexicographic order.
Running with --build also regenerates the certificates by finite search.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import json, sys
if not __debug__:
    raise RuntimeError("Assertions required")

PAIRS = list(combinations(range(4), 2))
# All pairs of integers below represent a + b sqrt(2), in units of 1/28.
Z=(0,0)
U=(14,0)
H=(14,7)
TEMPLATES=(
    (Z,Z,(28,-14),(0,14),(0,14),H),
    (Z,(84,-56),(84,-56),(56,-28),(-56,56),(-56,56)),
    (Z,(0,7),(0,7),U,U,H),
    (Z,Z,U,U,(42,-14),(42,-14)),
    (Z,(-84,63),(28,-14),(84,-49),(0,14),H),
    (Z,(8,2),(8,2),(4,8),(20,-2),(20,-2)),
)
# Dual vertices in cyclic order, with no denominator.
VERTICES=((1,0,-1,1),(-1,1,1,0),(1,-1,1,0),(-1,0,-1,1),
          (-1,0,1,-1),(1,-1,-1,0),(-1,1,-1,0),(1,0,1,-1))
CUTS=[[(j,4*int(b in cut)) for j,(a,b) in enumerate(PAIRS)
       if (a in cut)!=(b in cut)] for cut in ({0},{1},{2},{3},{0,1})]

def pos(x,y):
    if x*y>=0: return x+y>=0
    return (x>0)==(x*x>2*y*y)

def weights():
    for t,w in enumerate(TEMPLATES):
        A,B=map(sum,zip(*w))
        assert pos(A-60,B-8) # W >= 3 eta
        assert ((A,B)==(60,8))==(t==5)
        for a,b in w:
            assert pos(a,b) and pos(A-3*a,B-3*b)
        for v in sorted(set(permutations(w))):
            def enough(cut):
                x,y=map(sum,zip(*(v[i] for i,_ in cut)))
                return pos(3*x-A,3*y-B)
            if all(map(enough,CUTS[:4])):
                yield t,v

@lru_cache(None)
def in_ball(force):
    x=y=z=h=0
    for (a,b),index in force:
        c,d,e,f=VERTICES[index]
        x+=a*c+2*b*d
        y+=a*d+b*c
        z+=a*e+2*b*f
        h+=a*f+b*e
    return all(pos(28+a,b) for a,b in ((x,y),(-x,-y),(z,h),(-z,-h))) and \
           all(pos(i*x+j*z,28+i*y+j*h) for i,j in product((1,-1),repeat=2))

def accepts(v,g):
    for cut in CUTS:
        force=tuple((v[j], (g[j]+d)%8) for j,d in cut if v[j]!=Z)
        if not in_ball(force): return False
    return True

def normalize(g):
    """Apply all 8 automorphisms of the topology and all dual symmetries fixing angle zero after normalization."""
    a={p:t for p,t in zip(PAIRS,g)}
    a.update({p[::-1]:(t+4)%8 for p,t in zip(PAIRS,g)})
    orbit=[]
    for p in permutations(range(4)):
        if p[0]//2!=p[1]//2:continue
        v=[a[p[i],p[j]] for i,j in PAIRS]
        for sg in [1,-1]:orbit.append(tuple((sg*(t-v[0]))%8 for t in v))
    return min(orbit)

def sharp(g):
    """Normalize the zero-weight direction and check the five exposed rays."""
    a=normalize(g)
    assert a in ((0,0,1,1,3,4),(0,1,1,1,3,4),(0,1,2,3,1,0))
    if a[-1]==0: # exchange leaves 2 and 3
        a=(a[0],a[2],a[1],a[4],a[3],(a[5]+4)%8)
    assert a==(0,a[1],1,1,3,4)
    v=((20,-2),Z,(8,2),(8,2),(4,8),(20,-2))
    assert accepts(v,a) and sorted(v)==sorted(TEMPLATES[-1])
    # Admissibility is independently checked for all listed permutations.
    for cut,idx in zip(CUTS,(1,4,5,0,2),strict=True):
        x=y=z=h=0
        for j,d in cut:
            A,B=v[j]
            c,e,f,k=VERTICES[(a[j]+d)%8]
            x+=A*c+2*B*e
            y+=A*e+B*c
            z+=A*f+2*B*k
            h+=A*k+B*f
        dirs=[(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1)]
        assert [j for j,(s,t) in enumerate(dirs)
                if (s*x+t*z,s*y+t*h)==((0,28) if j%2 else (28,0))]==[idx]
    return normalize(g)

def main():
    W=list(weights())
    name=Path(__file__).with_name("four.json")
    def choices():
        for rest in product(range(8),repeat=5): yield (0,)+rest
    if '--build' in sys.argv:
        hits=[next(i for i,(_,v) in enumerate(W) if accepts(v,g)) for g in choices()]
        name.write_bytes((json.dumps(hits,separators=(',',':'))+'\n').encode('ascii'))
    hits=json.loads(name.read_text(encoding='ascii'))
    assert type(hits) is list and len(hits)==8**5
    freq=Counter(); critical=Counter()
    for g,i in zip(choices(),hits,strict=True):
        assert type(i) is int and 0<=i<len(W)
        t,v=W[i]
        assert accepts(v,g),(g,t,v)
        freq[t]+=1
        if t==5:critical[sharp(g)]+=1
    print('Admissible permutations',[sum(t==j for t,_ in W)for j in range(6)])
    print('Support assignments per row',[freq[j] for j in range(6)])
    assert sum(freq.values())==32768 and sorted(critical.values())==[8,8,8]
    print('Last row',dict(critical))
    print('Four-terminal lower bound (15+2 sqrt(2))/21 verified on all normalized cases.')
if __name__=='__main__':
    main()
