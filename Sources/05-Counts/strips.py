"""Finite proof of the horizontal and diagonal strip bounds in the paper.

Python 3.10+ standard library, assertions enabled. All arithmetic is integral.
Horizontal and diagonal row counts are measured separately.
"""
from itertools import product
from collections import deque, defaultdict
from functools import lru_cache


START = 0
END = 1


def sites(x,h,e):
    """Six terminals of a block, in centred lattice coordinates."""
    return {(x-2,h-e),(x-1,h),(x,h-1),(x,h+1),(x+1,h),(x+2,h+e)}


def make_graph(H,diag=False,clipped=False):
    """Construct and trim all possible transitions, keeping multiplicities."""
    columns = [()]
    by_parity = []
    for p in range(1 if diag else 2):
        Y = tuple(range(p,H+1,2))
        choices = [0]
        for signs in product((-1,0,1),repeat=len(Y)):
            c = tuple((y,e)for y,e in zip(Y,signs) if e)
            if not c:continue
            if clipped and any(y in (0,H) and e==1 for y,e in c):continue
            # Vertical neighbours with opposite signs share at least two sites.
            if any(z==y+2 and e!=f for (y,e),(z,f) in zip(c,c[1:])):continue
            choices.append(len(columns))
            columns.append(c)
        by_parity.append(choices)

    @lru_cache(None)
    def blocks(col,x):
        return tuple(sites(x,h-x,e) if diag else sites(x,h,e) for h,e in columns[col])

    @lru_cache(None)
    def pairs(a,b,g):
        # Contacts between the column g steps back and the current one.
        # With g=0 list each pair once, in the order the blocks are inserted.
        result = []
        for i,U in enumerate(blocks(a,-g)):
            for j,V in enumerate(blocks(b,0)):
                if g==0 and i>=j:continue
                common = U&V
                if len(common)>1:return None
                if common:
                    result.append((i,j,next(iter(common))))
        return tuple(result)

    def extend(state,c):
        p,old,comp = state
        labels = list(comp)
        touches = [{}for _ in columns[c]]
        letter = 0
        start = 0
        for k,a in enumerate(old+(c,)):
            crosses = pairs(a,c,4-k)
            if crosses is None:return
            for i,j,v in crosses:
                touches[j][v] = start+i
            # Finish the column two steps left of the new centres.
            for U in blocks(a,k-4):
                for x,y in U:
                    if x==-2:letter |= 1<<(y+1)
            start += len(columns[a])
        for group in touches:
            # One representative per shared terminal, even at triple contacts.
            u = len(labels)
            labels.append(u)
            for i in group.values():
                v = labels[i]
                if u==v:return
                labels = [u if x==v else x for x in labels]
        live = labels[len(columns[old[0]]):]
        if not live:
            if labels and len(set(labels))==1:
                return letter,END
            return
        if set(labels)!=set(live):return
        canonical = {}
        parts = tuple(canonical.setdefault(x,len(canonical))for x in live)
        return letter,(0 if diag else 1-p,old[1:]+(c,),parts)

    states = [START,END]
    number = {START:START,END:END}
    graph,back = defaultdict(list),defaultdict(set)
    def step(i,state,c):
        q = extend(state,c)
        if q is None:return
        x,T = q
        if T not in number:
            number[T]=len(states)
            states.append(T)
        j=number[T]
        graph[i].append((x,j))
        back[j].add(i)
    for p in range(len(by_parity)):
        for c in by_parity[p][1:]:
            step(START,(p,(0,0,0,0),()),c)
    i=2
    while i<len(states):
        state=states[i]
        for c in by_parity[state[0]]:
            step(i,state,c)
        i+=1
    live = {END}
    queue = [END]
    for j in queue:
        for i in back[j]-live:
            live.add(i)
            queue.append(i)
    assert START in live
    print("columns raw",len(columns),len(states))
    return {i:[(x,j) for x,j in graph[i] if j in live]for i in live}


def cosuffix(G):
    """B[i] contains every j from which some common suffix can be accepted."""
    back = defaultdict(lambda:defaultdict(list))
    for i,L in G.items():
        for x,j in L:back[j][x].append(i)
    B=defaultdict(set)
    B[END].add(END)
    Q=deque([(END,END)])
    while Q:
        i,j = Q.popleft()
        L,R = back[i],back[j]
        for x in L.keys()&R.keys():
            for a in L[x]:
                for b in R[x]:
                    if b in B[a]:continue
                    B[a].add(b)
                    B[b].add(a)
                    Q.append((a,b))
    assert all(i in B[i] for i in G)
    return B


def components(W,B):
    left = set(W)
    while left:
        reached = [left.pop()]
        for i in reached:
            new = left&B[i]
            left -= new
            reached.extend(new)
        yield tuple(sorted(reached))


def weighted_graph(G,B):
    """Vertices are supports. Entries of a row are column indices, with repeats."""
    start,end = (START,),(END,)
    number={start:START,end:END}
    Q=deque([start])
    D={END:[]}
    while Q:
        S=Q.popleft()
        by_letter=defaultdict(lambda:defaultdict(list))
        for k,i in enumerate(S):
            for x,j in G[i]:
                by_letter[x][j].append(k)
        arcs=[]
        for x,R in by_letter.items():
            for T in components(R,B):
                if T not in number:
                    number[T]=len(number)
                    Q.append(T)
                matrix=tuple(tuple(R[j])for j in T)
                arcs.append((x.bit_count(),number[T],matrix))
        D[number[S]]=arcs
    return D


def search(D,unique):
    """Close under transitions and verify the final inductive invariant."""
    store=defaultdict(set)
    Q=deque()
    def key(i,m):
        if unique:return i,0
        return i,(m%15 if m>6 else -m-1)
    def dominates(a,b):
        m,v=a
        n,w=b
        assert len(v)==len(w)
        if unique:return all(x>=y for x,y in zip(v,w))
        if m>n:return False
        assert (n-m)%15==0
        d=(n-m)//15
        return all((x<<d)>=y for x,y in zip(v,w))
    def add(i,m,v):
        R=store[key(i,m)]
        if any(dominates(a,(m,v))for a in R):return
        for a in tuple(R):
            if dominates((m,v),a):R.remove(a)
        R.add((m,v))
        Q.append((i,m,v))
    def move(i,m,v):
        for cost,j,M in D[i]:
            w=tuple(sum(v[k]for k in row)for row in M)
            yield j,m+cost,w
    add(START,0,(1,))
    while Q:
        i,m,v=Q.popleft()
        if (m,v) not in store[key(i,m)]:continue
        for step in move(i,m,v):add(*step)
    assert (0,(1,)) in store[key(START,0)]
    checks=0
    terminal=[]
    for (i,r),R in list(store.items()):
        for m,v in R:
            if i==END:
                assert len(v)==1 and (m-1)%5==0
                terminal.append(((m-1)//5,v[0]))
            for j,n,w in move(i,m,v):
                assert any(dominates(a,(n,w))for a in store[key(j,n)])
                checks+=1
    print("records peak checks",sum(map(len,store.values())),max(map(len,store.values())),checks)
    return sorted(terminal)


def run(H):
    print("terminal span",H+2)
    G=make_graph(H)
    B=cosuffix(G)
    print("states arcs co-suffix",len(G),sum(map(len,G.values())),sum(map(len,B.values())))
    D=weighted_graph(G,B)
    print("supports maps",len(D),sum(map(len,D.values())))
    ans=search(D,H<=1)
    print("terminal records",ans,flush=True)
    if H<=1:
        assert len(ans)==1 and ans[0][1]==1
    elif H<=3:
        assert ans==[(i,1)for i in range(1,5)]
    else:
        assert ans==[(i,1)for i in range(1,5)]+[(7,3),(9,5),(19,50)]



def diagonal(H):
    print("diagonal span",H+2)
    G=make_graph(H,True,True)
    B=cosuffix(G)
    print("states arcs co-suffix",len(G),sum(map(len,G.values())),sum(map(len,B.values())))
    D=weighted_graph(G,B)
    print("supports maps",len(D),sum(map(len,D.values())))
    if H==6:
        ans=search(D,True)
        assert len(ans)==1 and ans[0][1]==1
        print("terminal records",ans)
        return
    assert H==8
    assert all(1<=n<=6 for i in D for n,j,M in D[i])
    def dom(v,w):
        return all(a>=b for a,b in zip(v,w))
    layers=[defaultdict(list) for _ in range(85)]
    layers[0][START].append((1,))
    fib=[0,1]
    for i in range(15):fib.append(fib[-1]+fib[-2])
    ncheck=0
    totals=[]
    for m,layer in enumerate(layers):
        if m%5==1 and m>1:
            s=(m-1)//5
            assert layer.get(END)==[(fib[(s+1)//2],)]
            totals.append(layer[END][0][0])
        else:
            assert END not in layer
        for i,W in layer.items():
            for v in W:
                if 79<=m<=84:
                    L=layers[m-10].get(i,())
                    R=layers[m-20].get(i,())
                    assert any(all(a+b>=c for a,b,c in zip(x,y,v))
                               for x in L for y in R)
                    ncheck+=1
                for x,j,M in D[i]:
                    if m+x>84:continue
                    w=tuple(sum(v[a]for a in row)for row in M)
                    R=layers[m+x][j]
                    if any(dom(z,w) for z in R):continue
                    R[:]=[z for z in R if not dom(w,z)]
                    R.append(w)
    records=sum(len(R)for layer in layers for R in layer.values())
    print("records checks",records,ncheck)
    print("terminal counts",totals)


def sign_pair(a,b):
    # z_0=a,z_1=b,z_(k+2)=3 z_(k+1)-z_k remain nonnegative.
    if a<0 or b<0:return False
    x=3*a-2*b
    return x<=0 or x*x<=5*a*a


def contains(u,v,a,b,wrap):
    if wrap:
        return all(sign_pair(y-s,3*y-x-t)for x,y,s,t in zip(u,v,a,b))
    return all(sign_pair(x-s,y-t)for x,y,s,t in zip(u,v,a,b))


def diagonal12():
    print("diagonal span 12",flush=True)
    G=make_graph(10,True,True)
    B=cosuffix(G)
    print("states arcs co-suffix",len(G),sum(map(len,G.values())),sum(map(len,B.values())),flush=True)
    D=weighted_graph(G,B)
    print("supports maps",len(D),sum(map(len,D.values())),flush=True)
    del G,B
    assert all(1<=n<=7 for i in D for n,j,M in D[i])
    def dom(v,w):
        return all(a>=b for a,b in zip(v,w))
    def act(M,v):
        return tuple(v[row[0]] if len(row)==1 else sum(v[a]for a in row)for row in M)

    # Exact finite prefix layers. For the periodic tail retain only
    # the last 40 layers, giving two consecutive values per residue.
    layers=[{} for _ in range(186)]
    layers[0][START]=[(1,)]
    fib=[0,1]
    for i in range(20):fib.append(fib[-1]+fib[-2])
    records=0
    totals=[]
    for m,layer in enumerate(layers):
        records+=sum(map(len,layer.values()))
        if m%5==1 and m>1:
            s=(m-1)//5
            expected=(fib[(s+1)//2] if s%2 or s<6 else 2*fib[s//2-1])
            assert layer[END]==[(expected,)]
            totals.append(expected)
        else:
            assert END not in layer
        for i,W in layer.items():
            for n,j,M in D[i]:
                if m+n>185:continue
                dest=layers[m+n]
                for v in W:
                    w=act(M,v)
                    if j not in dest:
                        dest[j]=[w]
                        continue
                    R=dest[j]
                    if any(dom(z,w)for z in R):continue
                    R[:]=[z for z in R if not dom(w,z)]
                    R.append(w)
        if m<146:layers[m]=None
    print("records",records,"terminal counts",totals,flush=True)

    pairs=[]
    for m in range(146,166):
        P={}
        for i,V in layers[m].items():
            W=layers[m+20].get(i,())
            R=[]
            for u in V:
                # Heuristic choice only. All of the resulting inequalities
                # are verified exactly in the next loop.
                valid=[w for w in W if all(sign_pair(x,y)for x,y in zip(u,w))]
                assert valid
                v=min(valid,key=lambda w:(sum(abs(100*y-262*x)
                                              for x,y in zip(u,w)),w))
                R.append((u,v))
            P[i]=R
        pairs.append(P)
    del layers
    checked=0
    for h,P in enumerate(pairs):
        for i,R in P.items():
            for u,v in R:
                for n,j,M in D[i]:
                    a,b=act(M,u),act(M,v)
                    T=pairs[(h+n)%20].get(j,())
                    assert any(contains(p,q,a,b,h+n>=20) for p,q in T)
                    checked+=1
    print("pairs checks",sum(len(R)for P in pairs for R in P.values()),checked)


def main():
    if not __debug__:raise SystemExit("Enable assertions")
    for H in range(6):run(H)
    diagonal(6)
    diagonal(8)
    diagonal12()
    print("STRIPS PASS")


if __name__=="__main__":
    main()
