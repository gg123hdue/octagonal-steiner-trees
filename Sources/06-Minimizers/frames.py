"""Generate the finite list of signed tree and triangulation data.
No charts, witnesses or tables of admissible words are read.
A planted word starts with the direction going into the root.
Trees are built in positive cyclic order.
"""
from itertools import product
from functools import lru_cache
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('Enable assertions')
def canon(d):
    return ''.join(map(str,min(tuple((m+k*d[(j+k*i)%len(d)])%8 for i in range(len(d)))
        for k in (-1,1)for m in ((6,2)if k==-1 else(0,4))for j in range(len(d)))))


@lru_cache(None)
def words(n,f):
    if n==1:return [(f,)]
    t=(f+4)%8
    frame=[(j*3+(0 if t in(0,3,6)else 4))%8 for j in range(3)]
    k=frame.index(t)
    return [a+b for s in range(1,n) for a in words(s,frame[(k+1)%3]) for b in words(n-s,frame[(k+2)%3])]
def allwords(n):
    return sorted(set(canon((t,)+w)for t in (0,2,3,4,6,7) for w in words(n-1,(t+4)%8)))
@lru_cache(None)
def trees(seq):
    if len(seq)==1:return [(seq[0],((seq[0],),))]
    out=[]
    for i in range(1,len(seq)):
        for a,x in trees(seq[:i]):
            for b,y in trees(seq[i:]):
                for f in (0,4):
                    S=[(3*k+f)%8 for k in range(3)]
                    if a in S and S[(S.index(a)+1)%3]==b:
                        h=(S[(S.index(a)+2)%3]+4)%8
                        out.append((h,tuple((h,)+w for w in x+y)))
    return out
def pathseq(d):
    X,=[W for j,W in trees(d[1:])if j==(d[0]+4)%8]
    return ((),)+X
def pathh(p,q):
    k=0
    while k<min(len(p),len(q))and p[k]==q[k]:k+=1
    return [(t+4)%8 for t in q[k:][::-1]]+list(p[k:])
def rays(path):
    return [j for j in range(8)if all(not all((k-m)%8<=4 for k in path)or (j-m)%8<=3 for m in range(8))]
def graphs(d):
    X=pathseq(d)
    @lru_cache(None)
    def go(i,j):
        J=[]
        for f in rays(pathh(X[i],X[j])):
            if i+1==j:J.append((f,(),((i,j,f),)));continue
            for k in range(i+1,j):
                for a,p,L in go(i,k):
                    for b,q,R in go(k,j):
                        c=(f+4)%8
                        if((b-a)%8 in(2,3,4)and(c-b)%8 in(2,3,4)and(a-c)%8 in(2,3,4)):
                            J.append((f,(k,)+p+q,L+R+((i,j,f),)))
        return J
    return go(0,len(d)-1)

def generate(n,out):
    total=0
    W=allwords(n)
    for w in W:
        d=tuple(map(int,w))
        assert len(d)==n and set(d)<={0,2,3,4,6,7}
        M=graphs(d)
        total+=len(M)
        for _,p,L in M:
            out.write(w+' '+''.join(map(str,p))+' '+''.join(str(k)for i,j,k in L)+'\n')
    print('Order',n,'signed words',len(W),'frames',total,flush=True)
    assert (len(W),total)=={3:(1,2),4:(2,30),5:(2,187),6:(6,4124),7:(10,50512),8:(31,1206595)}[n]
if __name__=='__main__':
    with open(sys.argv[2],'w',encoding='ascii',newline='\n')as f:generate(int(sys.argv[1]),f)
