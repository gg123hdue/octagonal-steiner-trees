"""Read the 102-term formula and the obstruction along the peak ray."""
from chord import *

def main():
    A,G,J,B=data()
    x=(12+4*r,30-r,38-r,38-r,38-r,57-2*r,57-2*r)
    delta=sub(x,(z,)+x[:-1])
    L=min(dot(f,x)for f in A)
    singles=[(v,)for v in B]
    pairs=list(targets(A,G,J))
    Q=min(max(dot(v,delta)for v in p)for p in singles+pairs)
    assert min(delta)>=0 and 0<L<Q==(306+103*r)/2
    assert Q/L-1==(87558-61904*r)/78319
    assert [i for i,f in enumerate(A)if dot(f,x)==L]==[40]
    print('Peak-ray test. Base',L,'corrected',Q,'relative increase',Q/L-1)
    U,t=stationary(z,2)
    endpoints=[direction(k)[1]for k in(3,2)]
    for i,W in zip((40,41,43),('25671034','25634710','25346710')):
        rank={int(v):max(0,j-1)for j,v in enumerate(W)}
        def coeff(c):
            P=[z]*7
            for (j,k),w in c.items():P[max(rank[j],rank[k])]+=w
            return tuple(P)
        assert rank[1]<=5 and max(rank[1],rank[3])==5
        assert coeff(U)==A[i]and list(map(coeff,endpoints))==G[i]
        print('History',W,'gives base',i,'and both endpoint corrections.')
if __name__=='__main__':main()
