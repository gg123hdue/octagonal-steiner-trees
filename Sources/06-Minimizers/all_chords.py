"""Find all matching force graphs for direct realizations."""
from chord import *
import discover as d
DATA=ROOT/'source' if (ROOT/'source'/'upper.json').is_file()else ROOT.parent/'combined'/'checks'
def charts():
    for i,j,t,A,T,P,_ in json.loads((DATA/'upper.json').read_text())['drawings']:
        yield ('base' if i<0 else 'lift',i,j,t),A,T,P
    for i,j,A,T,P,_ in json.loads((DATA/'switch.json').read_text()):
        yield ('switch',i,j,0),A,T,P
def match(A,T,P):
    rot,order,dirs=d.ordered(A)
    p=d.positions(rot,A)
    R0=d.rank(T)
    supports={e:(j,R(*map(int,v.split(':'))))for e,(j,v)in zip(combinations(range(8),2),P)}
    ans=[]
    for shift in range(8):
        W=order[shift:]+order[:shift]
        Q=dirs[shift:]+dirs[:shift]
        for x,word in enumerate(seeds()):
            ds,_,h=info(word)
            if ds!=Q:continue
            miss=[]
            for (a,b),k in h.items():
                i,j=W[a],W[b]
                dx,dy=map(sub,p[i],p[j]);r=R0[i,j]
                row=add(mul(H[k][0],dx),mul(H[k][1],dy))
                if row==tuple(o if t==r else z for t in range(7)):continue
                s,v=supports[tuple(sorted((i,j)))]
                w=(rot+k+(4 if i<j else 0))%8
                if (s==w and v==0) or ((s+1)%8==w and v==1):continue
                miss.append(((a,b),(i,j),k,s,v,w))
            if miss:continue
            # Confirm the price directly for both endpoints of the
            # force interval, with no sign assumption on the arms.
            value=add(*(decode(w)for a,b,j,w in A))
            for t in (1-q,2*q):
                leaf=[force(i,t)for i in ds]
                total=add(*(mul(w,q0)for f,i in zip(leaf,W)for w,q0 in zip(f,p[i])))
                assert total==value
            ans.append((x,shift))
    assert ans
    return (*min(ans),order)
def verify_data(A,G,H):
    import os
    sys.path.insert(0,str(DATA))
    import check_upper as cu
    import check_switch as cs
    # Resolve the upper certificate in its own directory.
    start=Path.cwd()
    try:
        os.chdir(DATA)
        cu.verify(DATA,DATA/'upper.json')
        cs.audit()
    finally:os.chdir(start)
    C,T=cu.price_rows(DATA)
    cv=lambda v:tuple(R(w.a,w.b,w.d)for w in v)
    assert A==list(map(cv,C))and tuple(G)==cu.SPECIAL
    assert all(G[i]==list(map(cv,T[i][98:]))for i in G)
    for i,j,g,domain in cs.expanded(DATA):
        assert H[i][j]==cv(g)
    # The archive may append provenance after a slash. Rows match above.

def main():
    A,G,H0,B=data()
    verify_data(A,G,H0)
    J=separate()
    C=Counter();D=Counter();split=[]
    for key,X,T,P in charts():
        kind,i,j,t=key
        if kind!='switch'and j<98 and suffix(A[j])in J:
            split.append(key)
            continue
        x,shift,order=match(X,T,P)
        if kind=='base'and j in G:
            assert seeds()[x]==star and shift==0 and order==list(range(8))
            assert (1,3)not in h
        C[kind]+=1
        D[x]+=1
    assert C=={'base':60,'lift':20,'switch':5}and len(split)==66 and len(D)==42
    print('Compatible matches',dict(C),'on',len(D),'graphs, split charts',len(split))
    print('PASS. Every direct upper chart bounds all simultaneously added edges.')
if __name__=='__main__':main()
