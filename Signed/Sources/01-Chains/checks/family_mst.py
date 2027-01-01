"""Terminal-only MST along the entire family by an exact arrangement."""
from six_exact import coords, let, require, combinations
from qfield import Q,F,r,q,alpha
from family_verify import cases,at
x=[a for a,b in coords(0)[0]]
y=[a-u for (a,b),u in zip(coords(1)[0],x)]
edges=[i+j for i,j in combinations(let,2)]
def components(e):
    a,b=map(let.index,e)
    return [(x[2*a+i]-x[2*b+i],y[2*a+i]-y[2*b+i])for i in (0,1)]
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def coeff(a,t):
    return a if at(a,t)>=0 else (-a[0],-a[1])
def norm(e,t):
    a,b=[coeff(u,t)for u in components(e)]
    if at(a,t)<at(b,t):a,b=b,a
    return add(a,(q*b[0],q*b[1]))
def cut(a,P,l,h):
    if a[1]!=0:
        t=-(Q(0)+a[0])/a[1]
        if l<t and (h is None or t<h):P.add(t)
def mid(l,h):return l+1 if h is None else (l+h)/2
def by(P):return zip(sorted(P),sorted(P)[1:]+[None])
def mst(t):
    E=sorted(edges,key=lambda e:at(norm(e,t),t))
    colors={i:i for i in let}
    T=[];f=(Q(0),Q(0))
    for e in E:
        a,b=map(colors.get,e)
        if a==b:continue
        colors={i:(a if z==b else z)for i,z in colors.items()}
        f=add(f,norm(e,t))
        T.append(e)
    require(len(T)==5,'connectivity')
    return f,tuple(sorted(T))
def arrangement():
    P={Q(0)}
    for e in edges:
        a,b=components(e)
        for z in (a,b,add(a,b),diff(a,b)):cut(z,P,0,None)
    W=P.copy()
    for l,h in by(P):
        t=mid(l,h)
        forms=[norm(e,t)for e in edges]
        for a,b in combinations(forms,2):cut(diff(a,b),W,l,h)
    return [(l,h,*mst(mid(l,h)))for l,h in by(W)]
def compress(rows):
    L=[]
    for a,b,f,tree in rows:
        if L and L[-1][2]==f:
            L[-1]=(L[-1][0],b,f,L[-1][3]|{tree})
        else:L.append((a,b,f,{tree}))
    return L
def verify():
    rows=arrangement()
    print(len(rows),'order ranges')
    expected=[(3*r-4,(5*r,13-2*r)), (Q(1),(2+4*r,12-3*r)),(r,(10-4*r,4+5*r)),
              (Q(2),(10+2*r,5*r-2)),(None,(2+6*r,2+3*r))]
    require([(b,f)for a,b,f,o in compress(rows)]==expected,"MST phase table")
    require(len(rows)==13,'order count')
    for (l,h,v,T),goal in zip(compress(rows),['AC AD BD CE DF']+['AB AC BD CE DF']*2+['AB BC CD DE EF']*2):
        require(T=={tuple(goal.split())},'displayed tree')
        print(l,h,v,goal)
    P={l for l,h,m,o in rows}|{x[0]for x in cases()if x[0]is not None}
    for l,h in by(P):
        t=mid(l,h)
        s=next(v for p,w,v,_,_ in cases()if p is None or t<p)
        m=next(v for a,b,v,o in rows if b is None or t<b)
        for k in [l,t,h]:
            gap=at(s,k)-alpha*at(m,k)
            delta=(r-k)*(3*q/2) if k is not None and k<=r else 7*r/10*(1 if k is None else k-r)
            require(gap>=delta and ((gap==delta)==(k in (0,r,None))),'sharp stability')
    print('PASS: sharp one-sided bounds')
if __name__=='__main__':verify()
