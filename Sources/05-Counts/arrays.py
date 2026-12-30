"""Integer certificates for rectangular arrays. Python 3.10+, no packages."""
from functools import lru_cache


def edge(labels,i,j):
    a,b=labels[i],labels[j]
    if a==b:return False
    labels[:]=[a if x==b else x for x in labels]
    return True


def norm(labels):
    table={}
    return tuple(table.setdefault(x,len(table)) for x in labels)


@lru_cache(None)
def graph(n):
    """Construct the matrix as ordered lists of target states.
    The view within a row is reversed after each transfer, so the
    next external connection is always at position zero.
    """
    masks=[m for m in range(1<<n) if not m&(m<<1)]
    rev={m:sum(((m>>i)&1)<<(n-1-i) for i in range(n))for m in masks}
    inside={}
    for m in masks:
        U=list(range(n))
        for i in range(n-1):
            if not m&(3<<i):assert edge(U,i,i+1)
        inside[m]=tuple(U)
    states=[(0,(0,)*n)]
    index={states[0]:0}
    edges=[]
    for q,U in states:
        out=[]
        for m in masks:
            if q&m:continue
            d=list(inside[m])+[n+x for x in U]
            f=1|q|m
            for i in range(n):
                if (f>>i)&1 and not edge(d,i,i+n):break
            else:
                # No closed component may be lost.
                if set(d)==set(d[:n]):
                    target=rev[m],norm(reversed(d[:n]))
                    if target not in index:
                        index[target]=len(states)
                        states.append(target)
                    out.append(index[target])
        edges.append(out)
    # Keep only states lying on walks from the initial state back to it.
    prev=[[]for _ in states]
    for i,L in enumerate(edges):
        for j in L:prev[j].append(i)
    live={0}
    order=[0]
    for j in order:
        for i in prev[j]:
            if i not in live:live.add(i);order.append(i)
    ranks={x:i for i,x in enumerate(order)}
    return ([states[i]for i in order],
            [[ranks[j]for j in edges[i]if j in live]for i in order])


def action(G,v):
    return [sum(v[j]for j in L) for L in G]


def count(n,k):
    _,G=graph(n)
    v=[1]+[0]*(len(G)-1)
    for _ in range(k-1):v=action(G,v)
    return v[0]


def main():
    if not __debug__:raise SystemExit("Enable assertions")
    V,G=graph(2)
    assert G==[[0,1,2],[0,1],[0,2]]
    print("Two-column states and transitions",V,G)
    a,b=1,3
    for k in range(2,31):
        assert count(2,k)==a
        a,b=b,2*b+a
    print("Two-column recurrence checked through 30 rows")
    V,G=graph(12)
    assert V[0]==(0,(0,)*12) and 0 in G[0]
    assert len(G)==16219 and sum(map(len,G))==966941
    print("Twelve-column states and edges",len(G),sum(map(len,G)))
    v=[1]+[0]*(len(G)-1)
    for h in range(9):v=action(G,v)
    w=action(G,v)
    assert min(v)>0
    assert v[0]==3607666510062603
    assert all(b>=92*a for a,b in zip(v,w))
    assert 92*125**65>134**65
    print("Nine-step return count",v[0])
    print("Minimum integer slack",min(b-92*a for a,b in zip(v,w)))
    print("All comparisons passed. The per-terminal bound is > 134/125.")
    print("ARRAYS PASS")


if __name__=="__main__":
    main()
