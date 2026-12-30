"""Exhaust all pair-merger histories at the distinguished graph."""
from chord import *
def traces(c,cols):
    @lru_cache(None)
    def part(P):
        f=sum(a for (i,j),a in c.items()if P[i]!=P[j])
        k=8-len(set(P))
        mask=sum(1<<j for j,x in enumerate(cols)if x[k]<=f)
        nexts=[]
        for i,j in combinations(sorted(set(P)),2):
            nexts.append(tuple(i if a==j else a for a in P))
        return f,mask,nexts
    @lru_cache(None)
    def visit(P,M):
        f,m,S=part(P);M&=m
        if len(S)==1:return {}if M else {(f,):1}
        ans=Counter()
        for V in S:
            for row,n in visit(V,M).items():ans[(f,)+row]+=n
        return ans
    return visit(tuple(range(8)),(1<<len(cols))-1)

def histories(c,rows):
    @lru_cache(None)
    def part(P):
        f=sum(a for (i,j),a in c.items()if P[i]!=P[j])
        nexts=[]
        for i,j in combinations(sorted(set(P)),2):
            nexts.append(tuple(i if a==j else a for a in P))
        return f,nexts
    out=[]
    def visit(P,candidates,levels):
        f,S=part(P)
        candidates=[v for v in candidates if v[len(levels)]==f]
        if not candidates:return
        if len(S)==1:
            assert len(candidates)==1
            steps=levels+[P,S[0]]
            tags=''.join(str(next(i for i,A in enumerate(steps[1:])if A[a]==A[b]))for a,b in combinations(range(8),2))
            out.append((tags,candidates[0]));return
        for V in S:visit(V,candidates,levels+[P])
    visit(tuple(range(8)),rows,[])
    return out
def sym(t):
    G=dict(zip(combinations(range(8),2),t))
    for i in range(8):
        for k in (-1,1):
            yield ''.join(G[tuple(sorted(((i+a*k)%8,(i+b*k)%8)))]for a,b in combinations(range(8),2))

def branch_sets():
    A,G,H0,B=data()
    K=[]
    for i in G:
        U=[suffix(v)for j,v in enumerate(A)if j!=i]+list(map(suffix,G[i]))
        for h in H0[i]:K.append((i,U+[suffix(h)]))
    return B,K
def verify_rows(B,Y,build,C,key):
    Y=sorted(Y);out=[]
    assert not build
    for p,(tag,cert)in zip(Y,C[key],strict=True):
        if tag=='M':
            total=z;row=(z,)*7
            for i,w in cert:
                assert type(i)is int and 0<=i<len(B)
                a,=witness([w]);assert a>0
                total+=a;row=add(row,mul(a,B[i]))
            assert total==1 and bigger(p,row)
        else:
            assert tag=='W'
            y=witness(cert)
            assert len(y)==7 and min(y)>=0 and min(dot(v,y)for v in B)>dot(p,y)
            out.append(p)
    return out
