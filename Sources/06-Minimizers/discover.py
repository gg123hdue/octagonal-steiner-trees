"""Extract data for the active triangulation test from direct drawings."""
from one_point import *
import json
import collections
root=Path(__file__).resolve().parent
upper=root/'source' if (root/'source').exists()else root.parent/'upper'
def decode(row):return tuple(R(*map(int,v.split(':')))for v in row.split())
def charts():
    for ln in (upper/'drawing-direct.jsonl').read_text(encoding='ascii').splitlines():
        i,j,arcs,tree,_=json.loads(ln)
        if i!=-1:continue
        yield j,arcs,tree
def ordered(arcs):
    adj=collections.defaultdict(dict)
    for a,b,d,l in arcs:
        adj[a][b]=d;adj[b][a]=(d+4)%8
    assert len(adj)==14 and all(len(adj[i])==(1 if i<8 else 3)for i in adj)
    def frame(i):
        return next((j for j in range(8) if {(j+3*k)%8 for k in range(3)}==set(adj[i].values())),None)
    rot=frame(8)
    assert rot!=None
    for i in range(8,14):assert (frame(i)-rot)%4==0
    def dfs(parent,here):
        if here<8:return [here]
        rev=adj[here][parent]
        return sum((dfs(here,k)for k in sorted((k for k in adj[here]if k!=parent),key=lambda j:(adj[here][j]-rev)%8)),[])
    j,=adj[0]
    order=[0]+dfs(0,j)
    dirs=[(adj[next(iter(adj[i]))][i]-rot)%8 for i in order]
    return rot,order,dirs
def positions(rot,arcs):
    A=collections.defaultdict(list)
    for a,b,d,l in arcs:
        u=V[(d-rot)%8]
        v=tuple(mul(t,decode(l))for t in u)
        A[a].append((b,v));A[b].append((a,tuple(mul(-1,row)for row in v)))
    Z=(z,)*7
    p={0:(Z,Z)};Q=[0]
    for k in Q:
        for i,w in A[k]:
            if i in p:continue
            p[i]=tuple(add(x,y)for x,y in zip(p[k],w));Q.append(i)
    return p
def rank(tree):
    d={};a=[{i}for i in range(8)]
    for j,(u,v)in enumerate(tree):
        S,T=a[u],a[v]
        assert S.isdisjoint(T)
        for b in S:
            for c in T:d[b,c]=d[c,b]=j
        for k in S|T:a[k]=S|T
    assert len(d)==56
    return d
def active(j,arcs,tree):
    rot,order,dirs=ordered(arcs)
    p=positions(rot,arcs)
    ranks=rank(tree)
    cand={}
    for a,b in combinations(range(8),2):
        i,k=order[a],order[b]
        dx,dy=map(sub,p[i],p[k])
        r0=ranks[i,k]
        basis=tuple(o if t==r0 else z for t in range(7))
        J=[d for d,h in enumerate(H)if add(mul(h[0],dx),mul(h[1],dy))==basis]
        if J:cand[a,b]=(r0,J)
    return dirs,cand
def triang(cand,a=0,b=7):
    if (a,b)not in cand:return
    if b==a+1:
        yield [(a,b)];return
    for k in range(a+1,b):
        for A in triang(cand,a,k):
            for B in triang(cand,k,b):yield A+B+[(a,b)]
