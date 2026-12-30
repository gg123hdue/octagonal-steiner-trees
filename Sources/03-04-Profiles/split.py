"""Inclusion of all split, zero-entry and redundant correction comparisons."""
from chord import *
from itertools import combinations
def load():
    F,M,branches,B=data()
    old={i:[]for i in range(2,8)}
    for s in (ROOT/'prices.low').read_text(encoding='ascii').splitlines():
        old[int(s[0])].append(decode(s[1:]))
    return F,M,branches,B,old
def spl(m,old):
    allrows=[]
    for j in range(2,(m+1)//2+1):
        k=m+1-j
        for a,b in product(old[j],old[k]):
            for I in combinations(range(m-1),j-1):
                u,v=iter(a),iter(b)
                if j==k and 0 not in I:continue
                allrows.append(suffix(tuple(next(u if i in I else v)for i in range(m-1))))
    return allrows

def pairtests(A,G,s):
    return [(suffix(A[i]),suffix(G[i][0])) for i in (40,41)]
def alltests():
    A,G,H,B,old=load()
    for m in range(3,9):
        T=B if m==8 else list(map(suffix,old[m]))
        raw=spl(m,old)
        W=sorted(set(raw))
        cols=sorted(pareto(W))
        difficult=[f for f in W if not any(bigger(f,t)for t in T)]
        print('m',m,len(raw),len(W),len(cols),len(difficult),len(pareto(difficult)),flush=True)
        yield m,T,[(u,u)for u in sorted(pareto(difficult))]
    yield 9,B,pairtests(A,G,H)
    old[8]=A
    for m in range(3,9):
        D=sorted({suffix(v[1:])for v in old[m]})
        T=list(map(suffix,old[m-1]))
        assert set(T)<=set(D)
        if m==8:assert set(T)<={suffix(v[1:])for i,v in enumerate(A)if i not in G}
        worst=[v for v in D if not any(bigger(v,t)for t in T)]
        print('zero',m,len(D),len(worst))
        yield m+10,T,[(w,w)for w in worst]
def check(B,todo,cert):
    sums=Counter()
    for (x,y),(mix,wt) in zip(todo,cert,strict=True):
        a,=witness([wt])
        assert 0<=a<=1
        left=add(mul(1-a,x),mul(a,y))
        right=(z,)*len(x)
        total=z
        for j,t in mix:
            assert type(j)is int and 0<=j<len(B)
            b,=witness([t])
            assert b>0
            total+=b
            right=add(right,mul(b,B[j]))
        assert total==1 and bigger(left,right)
        sums[len(mix)]+=1
    print('Dominance certificates',len(todo),'support sizes',dict(sums))

def verify():
    cert=json.loads((ROOT/'split.json').read_text())
    A,G,H,B,old=load()
    assert len(A)==len(set(A))==98
    assert [len(old[i])for i in range(2,8)]==[1,1,2,6,14,28]
    assert old[2]==[(o,)] and old[3]==[(u,o)]
    assert old[4]==[((2+r)/4,u,o),((10-r)/14,(6+5*r)/14,o)]
    assert all(len(f)==i-1 and min(f)>0 for i in old for f in old[i])
    assert all(len(f)==7 and min(f)>0 for f in A)
    P0=(ROOT/'source/rowsd5.dat').read_text(encoding='utf8').splitlines()
    assert [decode(t.split('/')[0])for t in P0]==A
    for m,T,tasks in alltests():
        for f in (a for a,b in tasks):
            assert len(f)==len(T[0])
        check(T,tasks,cert[str(m)])
    y=(12+4*r,30-r,38-r,38-r,38-r,57-2*r,57-2*r)
    L=min(dot(a,y)for a in A)
    S=sub(y,(z,)+y[:-1])
    Q=min([dot(f,S)for f in B]+[max(dot(f,S),dot(g,S))for f,g in targets(A,G,H)])
    assert L==(1754+995*r)/14 and Q==(306+103*r)/2
    assert dot(G[40][1],y)==Q
    assert Q/L-1==(87558-61904*r)/78319>0
    X=(2848-12*r,9386-3396*r,11834-4220*r,11834-4220*r,11834-4220*r,17854-6483*r,17854-6483*r)
    assert mul(Q,X)==mul(36209,y)
    print('PASS split, leading zeros, extra pair tests and peak',Q/L-1)
if __name__=='__main__':verify()
