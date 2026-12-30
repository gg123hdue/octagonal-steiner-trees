"""Reconstruct profiles of orders 2..8 from 42 unranked weighted graphs.
The only geometric seeds in the synthesis are three direction / split
words per graph. The convex witnesses in profiles.json certify
redundancy and uniqueness. Expected tables are checked last.
"""
from one_point import *
from pathlib import Path
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
ROOT=Path(__file__).resolve().parent
def decode(row):return tuple(R(*map(int,v.split(':')))for v in row.split())
def force(j,v):
    A=((o,v-q),(-v,r-v),(v-1,-o))
    for k in range(3):
        if j==3*k:return A[k]
        if j==(3*k+4)%8:return mul(-1,A[k])
    raise ValueError(j)
def info(data):
    # Six internal split labels in preorder, 13 support indices in postorder.
    dirs,splits,heads=[list(map(int,s)) for s in data]
    assert len(dirs)==8 and sorted(splits)==list(range(1,7))
    assert len(heads)==13 and max(heads)<8
    assert set(dirs)<={0,2,3,4,6,7}
    tri={}
    seq=[]
    def make(a,b):
        if a+1<b:
            k=splits.pop(0)
            assert a<k<b
            make(a,k);make(k,b)
            tri[a,b]=k
        seq.append((a,b))
    make(0,7)
    assert len(seq)==13 and len(tri)==6
    return dirs,tri,dict(zip(seq,heads))

def solve(dirs,tri,rays,v):
    F=[force(i,v)for i in dirs]
    assert add(*F)==O
    P={(i,i+1):add(*F[:i+1])for i in range(7)}
    mux={}
    for (a,b),k in tri.items():
        l,s=(a,k),(k,b)
        f,g=H[rays[l]],H[rays[s]]
        t=det(f,g)
        assert t!=0
        d=sub(P[l],P[s])
        mux[l]=det(d,g)/t
        mux[s]=det(d,f)/t
        P[a,b]=sub(P[l],mul(mux[l],f))
        assert P[a,b]==sub(P[s],mul(mux[s],g))
    h=H[rays[0,7]]
    mux[0,7]=dot(P[0,7],h)/dot(h,h)
    return mux,det(P[0,7],h)
def graph(seed):
    d,t,h=info(seed)
    low=1-q;high=2*q
    _,A=solve(d,t,h,low)
    _,B=solve(d,t,h,high)
    assert A!=B and A*B<=0
    v=(low*B-high*A)/(B-A)
    c,e=solve(d,t,h,v)
    assert e==0 and low<v<high and min(c.values())>0
    leaves=[O]*8
    for i,j in h:
        val=mul(c[i,j],H[h[i,j]])
        leaves[i]=add(leaves[i],val)
        leaves[j]=sub(leaves[j],val)
    assert leaves==[force(i,v)for i in d]
    assert all(dual(x)==1 for x in leaves)
    return v,c
def suffix(A):
    return tuple(sum(A[i:])for i in range(len(A)))
def pareto(rows):
    keep=[]
    for row in rows:
        if any(all(a<=b for a,b in zip(x,row))for x in keep):continue
        keep=[x for x in keep if not all(a<=b for a,b in zip(row,x))]
        keep.append(row)
    return tuple(keep)
def lines(c):
    @lru_cache(None)
    def wt(a,b):
        return sum((v for (i,j),v in c.items() if ((a>>i)&1 and (b>>j)&1) or ((b>>i)&1 and (a>>j)&1)),z)
    @lru_cache(None)
    def visit(p):
        if len(p)==1:return ((),)
        M=sum(wt(a,b)for a,b in combinations(p,2))
        tail=[]
        for a,b in combinations(p,2):
            if wt(a,b)>0:
                ps=tuple(sorted([x for x in p if x!=a and x!=b]+[a+b]))
                tail.extend(visit(ps))
        return tuple((M,)+x for x in pareto(tail))
    return visit(tuple(1<<i for i in range(8)))
def active_sets(p,q):
    n=len(p);m=len(q)
    for I in combinations(range(m+n),n):
        t=[None]*(m+n)
        for i,v in zip(I,p):t[i]=v
        it=iter(q)
        yield tuple(next(it)if x==None else x for x in t)
def price(v):
    return tuple(x-y for x,y in zip(v,v[1:]+(z,)))

def seeds():
    book=[]
    for ln in (ROOT/'graphs.txt').read_text(encoding='ascii').splitlines():
        if not ln.strip():continue
        d,k,*normals=ln.split()
        for h in normals:book.append((d,k,h))
    assert len(book)==len(set(book))==42
    return book

def profiles():
    D=seeds()
    graphs=[graph(seed)for seed in D]
    assert len({tuple(sorted(c.values()))for v,c in graphs})==42
    stats=Counter(v for v,c in graphs)
    print('Graph seeds',len(graphs),'parameters',len(stats),'minimum edge',min(min(c.values())for _,c in graphs),flush=True)
    assert len(stats)==21 and min(min(c.values())for _,c in graphs)==(-4+3*r)/8
    G={}
    number=Counter()
    for j,(v,c)in enumerate(graphs):
        result=lines(c)
        number[len(result)]+=1
        for g in result:G.setdefault(g,[]).append(j)
    nondom=tuple(sorted(pareto(G)))
    assert len(G)==187 and len(nondom)==118
    print('Distinct within-graph suffix minima',len(G),'joint antichain',len(nondom),flush=True)
    return G,nondom

def candidates(m,old,base):
    tails=set(line[-m+1:]for line in base)
    joined=set()
    for j in range(2,(m+1)//2+1):
        k=m+1-j
        for a,b in product(old[j],old[k]):
            for choice in active_sets(a,b):joined.add(suffix(choice))
    values=sorted(pareto(sorted(tails|joined)))
    return values,joined

def encode(x):return [x.a,x.b,x.d]
def witness(t):
    assert len(t)>0 and all(len(v)==3 and all(type(a)is int for a in v)for v in t)
    return tuple(R(*v)for v in t)

def verify(pool,cert):
    good=cert['unique']
    bad=cert['convex']
    d=len(pool[0]);indices=[]
    for k,y in good:
        assert 0<=k<len(pool)
        v=witness(y)
        assert len(v)==d and min(v)>=0 and max(v)>0
        c=dot(pool[k],v)
        assert all(dot(q,v)>c for i,q in enumerate(pool)if i!=k)
        indices.append(k)
    assert sorted(set(indices))==indices
    seen=set(indices)
    for k,mix in bad:
        assert 0<=k<len(pool)and k not in seen
        seen.add(k)
        v=[z]*d;weight=z
        for i,y in mix:
            assert i in indices
            a,=witness([y])
            assert a>0
            weight+=a
            v=add(v,mul(a,pool[i]))
        assert weight==1 and all(a>=b for a,b in zip(pool[k],v,strict=True))
    assert seen==set(range(len(pool)))
    return [price(pool[k]) for k in indices]

def main():
    cert=json.loads((ROOT/'profiles.json').read_text(encoding='ascii'))
    G,A=profiles()
    old={}
    for m in range(2,9):
        entries,J=candidates(m,old,A)
        old[m]=verify(entries,cert[str(m)])
        print('order',m,'candidates',len(entries),'retained',len(old[m]),'from joins',sum(suffix(v)in J for v in old[m]),flush=True)
    direct=[suffix(v)for v in old[8] if suffix(v)not in J]
    assert len(direct)==60 and all(len(G[v])==1 for v in direct)
    assert set().union(*(set(G[v])for v in direct))==set(range(42))
    assert all(suffix(v)not in G for v in old[8]if suffix(v)in J)
    print('Each graph has a private exposed eight-site row. Every direct row has just one graph.')
    if sys.argv[1:]==['--standalone']:return
    if sys.argv[1:]:raise SystemExit('Only --standalone is supported')
    expected={k:[]for k in range(2,9)}
    for ln in (ROOT/'prices.low').read_text(encoding='ascii').splitlines():
        expected[int(ln[0])].append(decode(ln[1:]))
    expected[8]=[decode(ln)for ln in (ROOT/'rowsd5.dat').read_text(encoding='ascii').splitlines()]
    assert all(sorted(expected[m])==sorted(old[m]) for m in old)
    print('All',sum(map(len,old.values())),'candidate price rows agree with the archived tables.')
if __name__=='__main__':main()
