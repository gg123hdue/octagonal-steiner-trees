"""Independent, exact verifier for the six-terminal examples (Python 3.10+).
No optimization software and no lattice theorem are used.
Coordinates and costs are elements of Q(sqrt(2)), with a common
denominator in each record. Rays are integer, and diagonal cost is sqrt(2).
"""
from itertools import combinations
from functools import cmp_to_key
from collections import Counter
from math import gcd
from pathlib import Path
import json,sys
def require(ok,why):
    if not ok:raise ValueError(why)
def neg(a,b):
    if b>=0:return a<0 and a*a>2*b*b
    return a<=0 or 2*b*b>a*a
def sgn(a,b):return -1 if neg(a,b) else int(bool(a or b))
def reduced(a,b,w):
    d=gcd(a,b,w)
    return a//d,b//d,w//d
def cmp(u,v):return sgn(u[0]*v[2]-v[0]*u[2],u[1]*v[2]-v[1]*u[2])
def mul(u,v):
    a,b=u;c,d=v
    return a*c+2*b*d,a*d+b*c
def combine(rows):
    return sum(a for a,b in rows),sum(b for a,b in rows)
def times(data,vec):
    return combine([mul(x,y) for x,y in zip(data,vec)])
def rank(mat):
    rows=[list(x) for x in mat]; height=len(rows)
    pivot=0
    for j in range(len(rows[0])):
        k=next((i for i in range(pivot,height) if rows[i][j]),None)
        if k is None:continue
        x=rows[k];rows[k]=rows[pivot];rows[pivot]=x
        for i in range(pivot+1,height):
            if rows[i][j]:
                a=rows[i][j]
                rows[i]=[x[j]*u-a*v for u,v in zip(rows[i],x)]
        pivot+=1
    return pivot
let="ABCDEF"
rays=((1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1))
cost=[(1,0) if i%2==0 else (0,1) for i in range(72)]
def inv(s):return ''.join(x for x in let if x not in s)
def pairs(s):return (''.join(t) for t in combinations(s,2))
def trees():
    for pair in combinations(let[1:],2):
        mid='A'+''.join(pair)
        for i in pairs(mid):
            for j in pairs(inv(mid)):yield i,mid,j
    for m in let[1:]:
        a="A"+m
        for n in inv(a)[1:]:
            b=inv(a)[0]+n
            yield a,b,inv(a+b)
def matrix(name):
    return [[(int(i in e)-int("F" in e))*v[j] for e in (*let,*name) for v in rays]
        for i in let[:-1] for j in (0,1)]
def coords(k):
    # ideal = X(1,sqrt(2))/2. With integer k the output is X(1,k).
    if k=='six':return [(v,0) for v in (0,1,-2,0,0,-1,2,0,2,-2,4,-1)],1
    if k=='ideal':
        return [(0,-1),(2,1),(0,0),(0,0),(1,1),(3,0),(1,2),(1,-1),(2,3),(4,-1),(2,4),(2,-2)],2
    return [(v,0) for v in (-k,2+k,0,0,1+k,3,1+2*k,1-k,2+3*k,4-k,2+4*k,2-2*k)],1
def rhs(k):
    if isinstance(k,tuple):return k
    raw,w=coords(k)
    return [(a-raw[10+i%2][0],b-raw[10+i%2][1])for i,(a,b)in enumerate(raw[:10])],w
def dual(A,k,d,y):
    require(type(d)==int and d>0 and len(y)==10, "dual shape")
    require(all(len(v)==2 and all(type(u)==int for u in v) for v in y),"dual field")
    tight=[]
    for j,col in enumerate(zip(*A)):
        a,b=times([(m,0)for m in col],y)
        s=sgn(cost[j][0]*d-a,cost[j][1]*d-b)
        require(s>=0,'invalid dual support')
        if not s:tight.append(j)
    vec,w=rhs(k)
    v=times(vec,y)
    return tight,reduced(*v,d*w)
def case(name,record,k):
    A=matrix(name)
    d,x,z,y=record
    active,val=dual(A,k,z,y)
    require(type(d)==int and d>0 and [j for j,u,v in x]==active,'wrong support')
    vec,w=rhs(k)
    for j,a,b in x:
        require(all(type(r)==int for r in (j,a,b)) and sgn(a,b)>0,'primal positivity')
    for row,(u,v) in zip(A,vec):
        p=sum(row[j]*a for j,a,b in x)
        q=sum(row[j]*b for j,a,b in x)
        require(w*p==d*u and w*q==d*v,'primal displacement')
    primal=times([cost[j]for j,u,v in x],[(u,v)for j,u,v in x])
    require(reduced(*primal,d)==val,'primal dual mismatch')
    r=rank([[row[j] for j in active]for row in A])
    return val,len(active)-r
def analyze(data):
    T=list(trees())
    require(len(set(T))==len(T)==105,'bad enumeration')
    for k in ('six','ideal'):
        results={name:case(name,data[k]['.'.join(name)],k) for name in T}
        values=sorted(set(v for v,d in results.values()),key=cmp_to_key(cmp))
        print(k, len(values),'distinct values')
        for v in values:
            ids=[name for name in T if results[name][0]==v]
            hist=Counter(results[node][1] for node in ids)
            print(' ',v,len(ids),dict(sorted(hist.items())),' '.join('.'.join(n)for n in ids)if len(ids)<=5 else '')
        if k=='six':
            require(values[0:2]==[(7,2,1),(9,1,1)],'lattice first levels')
            require(sum(v==values[0] for v,d in results.values())==5,'optimal count')
            require(sum(v==values[1] for v,d in results.values())==4,'second count')
            require(results['AB','ABC','EF']==(values[0],3),'moving family')
            require(len(values)==11 and values[2]==(5,4,1),'integer levels')
            for name,(v,k0)in results.items():
                if name[1]=='ABC':
                    m0=0 if name[0]=='AB'or name[2]=='EF'else 1
                    require(v==values[m0]and k0==(2 if m0 else 3 if name==('AB','ABC','EF')else 0),'nine values')
                else:require(cmp(v,values[2])>=0,'remaining trees')
        else:
            require(len(values)==18 and values[0]==(7,1,1),'ratio example')
            require([name for name in T if results[name][0]==values[0]]==[('AB','ABC','EF')],'ideal unique')
            require(results['AB','ABC','EF'][1]==0,'ideal rigidity')
            require(values[1]==(16,1,2),'ideal second length')
            require({name for name in T if results[name]==(values[1],1)}=={('AB','ABC','DF'),('AC','ABC','EF')},'ideal second set')
            require(sum(v==values[1] for v,d in results.values())==2,'ideal second multiplicity')
    gaps={}
    for name in T:
        A=matrix(name)
        d,y=data['range']['.'.join(name)]
        g=[]
        for k in (1,2):
            _,(a,b,c)=dual(A,k,d,y)
            g.append(reduced(a-c*(8+2*k),b-c*3*k,c))
        gaps[name]=min(g,key=cmp_to_key(cmp))
    m=min(gaps.values(),key=cmp_to_key(cmp))
    require(m==(0,0,1) and [n for n in T if gaps[n]==m]==[('AB','ABC','EF')],'parametric support')
    print('parametric lower bound',m)
    for name,g in gaps.items():
        if g[0]==g[1]==0 or neg(*g[:2]):print(' special',name,g)
    print('PASS')
if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('six_witness.json')
    analyze(json.loads(path.read_text(encoding='ascii')))
