"""A single exact eight-site query. Standard library, no LP, no branch search.
Reads the coefficient list and the drawing data, ignores their proof fields.
The cost formulas use the theorem of the paper. For each input the returned
network and its MST are verified anew, independently of the theorem.
"""
import argparse
import json
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from octfield import K, Z, U, R, row, dot
from upper_form import price_rows

HOME=Path(__file__).resolve().parent
I=(40,41,43)
PEAK=(12+4*R,30-R,38-R,38-R,38-R,57-2*R,57-2*R)
TEST=(67,148,149,207,239,240,241)
D=((U,Z),(R/2,R/2),(Z,U),(-R/2,R/2),(-U,Z),(-R/2,-R/2),(Z,-U),(R/2,-R/2))

def norm(x,y):
    a,b=sorted((abs(x),abs(y)))
    return b+(R-1)*a

def read(s):
    if ':' in s:
        a,b,d=map(int,s.split(':'))
        if not d:raise ValueError('zero denominator')
        return K(a,b,d)
    t=Fraction(s)
    return K(t.numerator,0,t.denominator)

def show(t):
    # Decimal text never determines which branch wins.
    with localcontext()as ctx:
        ctx.prec=35+max(len(str(abs(t.a))),len(str(abs(t.b))))*2
        return format((t.a+Decimal(2).sqrt()*t.b)/t.d,'.16g')

def formula(x):
    if len(x)!=7 or x[0]<0 or list(x)!=sorted(x):raise ValueError('supply seven nonnegative ordered entries')
    F,A=price_rows(HOME)
    f=[dot(a,x)for a in F]
    l=min(f)
    w={i:min(dot(a,x)for j,a in enumerate(A[i])if j!=i)for i in I}
    c,d,e,t=(8-5*R)/7,(3-R)/7,(4*R-5)/7,(13*R-18)/28
    g={i:dot(A[i][99],x)for i in I}
    deltas=[y-z for y,z in zip(x,[Z]+list(x[:-1]))]
    h={40:(f[40]+c*deltas[3],g[40]-e*deltas[3]-d*deltas[4]),
       41:(f[41]+t*deltas[2],),
       43:(f[43]+c*deltas[5],g[43]-e*deltas[5])}
    p=max([l]+list(w.values()))
    q=max([l]+[min(w[i],max(h[i]))for i in I])
    # An equivalent expression with 102 convex functions.
    cv=[a for j,a in enumerate(f)if j not in I]
    cv.extend(max(f[i],g[i])for i in I)
    cv.append(max(f[43],dot(A[43][98],x)))
    cv.extend(max(v)for v in h.values())
    assert len(cv)==102 and min(cv)==q
    assert l<=q<=p and q*78319<=l*(165877-61904*R)
    return {'disk':l,'old':p,'plane':q,'overcharge':p-q,
            'relative':(q-l)/l if l else None,
            'disk_rows':[i for i,y in enumerate(f)if y==l],
            'branches':{i:(w[i],*h[i]) for i in I}}

def charts():
    for i,j,s,T,*_ in json.loads((HOME/'upper.json').read_text())['drawings']:
        yield ('base'if i==-1 else 'lift',i,j,s),T
    for i,j,T,*_ in json.loads((HOME/'switch.json').read_text()):
        yield ('switch',i,j),T

def kruskal(P):
    edges=[]
    for a,b in combinations(range(8),2):
        x,y=P[a]
        u,v=P[b]
        edges.append((norm(x-u,y-v),a,b))
    assert len(edges)==28
    group=list(range(8))
    mst=[]
    for w,i,j in sorted(edges):
        a,b=group[i],group[j]
        if a!=b:
            group=[a if z==b else z for z in group]
            mst.append((i,j,w))
    assert len(mst)==7 and len(set(group))==1
    return mst

def draw(T,x,target):
    arcs=[(i,j,d,dot(row(c),x))for i,j,d,c in T]
    if any(w<0 for i,j,d,w in arcs)or sum(w for i,j,d,w in arcs)!=target:return
    n=len(arcs)+1
    assert 8<=n<=14
    adj=[[]for _ in range(n)]
    for i,j,d,w in arcs:
        assert 0<=i<n and 0<=j<n and 0<=d<8
        adj[i].append((j,d,w))
        adj[j].append((i,(d+4)%8,w))
    P=[None]*n
    P[0]=(Z,Z)
    todo=[0]
    while todo:
        i=todo.pop()
        for j,d,w in adj[i]:
            X,Y=P[i]
            a,b=D[d]
            Q=X+w*a,Y+w*b
            if P[j] is None:
                P[j]=Q
                todo.append(j)
            else:assert P[j]==Q
    assert None not in P
    for i,j,d,w in arcs:
        assert norm(P[i][0]-P[j][0],P[i][1]-P[j][1])==w
    mst=kruskal(P)
    if tuple(w for i,j,w in mst)!=tuple(x):return
    return {'points':P,'network':arcs,'mst':mst}

def query(x):
    summary=formula(x)
    for key,T in charts():
        network=draw(T,x,summary['plane'])
        if network:
            return dict(summary,x=x,chart=key,**network)
    raise RuntimeError('no realizing chart found')

def convert(obj):
    if isinstance(obj,K):return str(obj)
    if isinstance(obj,dict):return {str(k):convert(v)for k,v in obj.items()}
    if isinstance(obj,(tuple,list)):return list(map(convert,obj))
    return obj

def test():
    from collections import Counter
    from random import Random
    t=query(tuple(map(K,TEST)))
    assert (t['disk'],t['plane'],t['old'])==((7703+5473*R)/14,(7719+5463*R)/14,(2918+1057*R)/4)
    q=query(PEAK)
    assert q['relative']==(87558-61904*R)/78319 and q['plane']==(306+103*R)/2
    values=json.loads((HOME/'strict-witnesses.json').read_text())
    counts=Counter()
    rng=Random(307)
    for x in values+[[0]*k+[1]*(7-k)for k in range(8)]+[sorted(rng.randrange(60)for _ in range(7))for _ in range(51)]:
        z=query(tuple(map(K,x)))
        counts[z['chart'][0]]+=1
    assert len(counts)==3
    print('PASS exact drawing and independent Kruskal checks at peak, counterexample,',dict(counts))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('x',nargs='*',help='seven sorted integers, fractions, decimals or a:b:d for (a+b sqrt(2))/d')
    p.add_argument('--example',choices=['peak','correction','units'])
    p.add_argument('--json',action='store_true')
    p.add_argument('--test',action='store_true')
    a=p.parse_args()
    if a.test:return test()
    if a.example and a.x:p.error('select a preset or enter a list')
    if a.example:x={'peak':PEAK,'correction':tuple(map(K,TEST)),'units':(U,)*7}[a.example]
    else:
        if len(a.x)!=7:p.error('enter seven lengths or choose --example')
        try:x=tuple(map(read,a.x))
        except (ValueError,ZeroDivisionError)as err:p.error(str(err))
    try:z=query(x)
    except ValueError as err:p.error(str(err))
    if a.json:
        print(json.dumps(convert(z),indent=2))
        return
    print('a:b:d means (a + b sqrt(2))/d')
    print('ordered input',x)
    for k in ('disk','plane','old','overcharge','relative'):
        v=z[k]
        print(f'{k:12}',v,show(v) if v is not None else 'undefined')
    print('active disk rows',z['disk_rows'],'drawing',z['chart'])
    print('points 0--7 are terminals')
    for i,v in enumerate(z['points']):print(i,*v)
    print('network (start, end, direction, length)',*z['network'],sep='\n')
    print('verified MST (start, end, length)',*z['mst'],sep='\n')
if __name__=='__main__':main()
