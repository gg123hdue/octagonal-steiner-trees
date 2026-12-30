"""Recover the pure tree shapes. A cyclic reading starts at leaf zero."""
from profiles import *
@lru_cache(None)
def trees(seq):
    # Store the direction from parent to root of a planted subtree.
    # A one-leaf subtree has just its given direction.
    if len(seq)==1:return Counter({seq[0]:1})
    out=Counter()
    for i in range(1,len(seq)):
        for a,c in trees(seq[:i]).items():
            for b,d in trees(seq[i:]).items():
                for f in (0,4):
                    S=[(3*k+f)%8 for k in range(3)]
                    if a in S and S[(S.index(a)+1)%3]==b:
                        out[(S[(S.index(a)+2)%3]+4)%8]+=c*d
    return out

def canon(d):
    return ''.join(map(str,min(tuple((m+k*d[(j+k*i)%8])%8 for i in range(8))
        for k in (-1,1)for m in ((6,2)if k==-1 else(0,4))for j in range(8))))

def main():
    counts=Counter()
    for seed in seeds():
        d,tri,h=info(seed)
        assert trees(tuple(d[1:]))[(d[0]+4)%8]==1
        counts[canon(d)]+=1
        for t in (1-q,2*q):
            for m in (0,4):
                word=[(3*i+m)%8 for i in range(3)]
                assert add(*(force(j,t)for j in word))==O
                for j in word:
                    a=force(j,t)
                    assert dual(a)==1 and dot(a,V[j])==1 and force((j+4)%8,t)==mul(-1,a)
    assert counts=={'00034447':23,'00236447':10,'00244367':2,'00343477':7}
    assert len(set(d for d,k,h in seeds()))==10
    print('PASS. Each of the ten words determines a unique signed tree.')
    print('Graph counts by dihedral type',dict(sorted(counts.items())))
if __name__=='__main__':main()
