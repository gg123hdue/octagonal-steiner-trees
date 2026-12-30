"""Independent arithmetic check of the three first integral failures.
Only nonnegative linear combinations, sign tests in Q(sqrt(2)) and binary
splits between successive integers are used. Does not import the generator.
"""
from pathlib import Path
import json
from octfield import K, R
from upper_form import price_rows
from evaluate import query
if not __debug__:raise RuntimeError('Enable assertions')
HERE=Path(__file__).resolve().parent
GOAL={9:(2,5,6,6,7,9,9),36:(9,18,22,22,25,36,36),134:(35,97,100,101,126,133,134)}

def prices(i):
    F,A=price_rows(HERE)
    c,d,e,t=(8-5*R)/7,(3-R)/7,(4*R-5)/7,(13*R-18)/28
    def add(a,j,k):
        return [v+k*((h==j)-(h==j-1))for h,v in enumerate(a)]
    f,g=F[i],A[i][99]
    if i==40:b=[add(f,3,c),add(add(g,3,-e),4,-d)]
    if i==41:b=[add(f,2,t)]
    if i==43:b=[add(f,5,c),add(g,5,-e)]
    return list(A[i])+b

def bound(j,u,s):
    return [s*int(k==j)for k in range(7)]+[-u*s]

def read(path=HERE/'thresholds.json'):
    def num(v):return type(v)is int
    data=json.loads(Path(path).read_text())
    want=[(N,i,h)for N in GOAL for i in [40,41,43]for h in
          (([1]if i==41 else[1,2])if N==36 else[0])]
    assert [(n,i,h)for n,i,h,c,t in data]==want
    counts=[0,0,0,0]
    for N,i,v,cuts,tree in data:
        assert all(map(num,[N,i,v]))
        A=prices(i)
        base=[[-1]*7+[N]]+[bound(j,int(N==134 and j!=0),1)for j in range(7)]
        for j,k,scale,c in cuts:
            assert len(c)==7 and all(map(num,[j,k,scale,*c]))and scale>0
            assert (0<=j<100 and j!=i and 100<=k<len(A))or (v>0 and j==99+v and k==i)
            for a in range(7):
                assert scale*c[a]>=10**7*(sum(A[j][a:])-sum(A[k][a:]))
            base.append(c+[-1])
            counts[0]+=1
        def visit(t,M):
            if t==[-1]:
                assert num(t[0])
                counts[3]+=1
                z=[a-b for a,b in zip(GOAL[N],(0,)+GOAL[N])]
                assert M[:14]==[bound(h,z[h],sgn)for h in reversed(range(7))for sgn in (-1,1)]
            elif isinstance(t[0],list):
                counts[2]+=1
                row=[0]*8
                for j,w in t:
                    assert num(j)and 0<=j<len(M)and num(w)and w>0
                    row=[a+w*b for a,b in zip(row,M[j])]
                assert max(row)<=0 and row[-1]<0
            else:
                j,u,l,h=t
                assert num(j)and num(u)and 0<=j<7
                counts[1]+=1
                visit(l,[bound(j,u,-1)]+M)
                visit(h,[bound(j,u+1,1)]+M)
        visit(tree,base)
    for n,x in GOAL.items():
        assert n==x[-1] and (n!=134 or len(set(x))==7)
        z=query(tuple(map(K,x)))
        assert z['plane']<z['old']
        assert (z['disk']<z['plane'])==(n!=9)
        print(n,x,z['disk'],z['plane'],z['old'],z['chart'])
    assert counts[3]==3 and counts[2]+counts[3]==counts[1]+len(want)
    print('PASS three unique first failures. Order cuts, splits, contradictions, allowed points:',*counts)
if __name__=='__main__':read()
