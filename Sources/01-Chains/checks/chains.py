"""Theorem on all orientations of two rows, including every square of a path.
Exact verification from the movement graph in strips.py. With --build, regenerate
the potentials and then check every inequality. Only the Python standard library.
"""
from collections import defaultdict
from pathlib import Path
import json,sys
from quadratic import R,r,u,q
from strips import (graph,frames,generators,force,phi,dot,side,plus,mul,
                    vector,potentials)
if not __debug__:raise RuntimeError('Run without -O')

Z=R()
I=R(1)
alpha=(7+r)/10
m=3*u-2

def alternate(s):
    return ((I/2+u*s,1-q/2-(1-u)*s),(-I/2+s,1-q/2+q*s))

def lift(edges,cut):
    """Accept paths with at least cut leaves. Keep the count capped at cut."""
    adj=defaultdict(list)
    for i,j,_,move in edges:adj[i].append((j,move))
    states=[(i,1) for i in range(3)]
    index={s:i for i,s in enumerate(states)}
    result=[]
    for i,(vertex,count) in enumerate(states):
        for j,move in adj[vertex]:
            num=min(cut,count+1+move[7])
            if j<0:
                if num!=cut:continue
                dest=-1
            else:
                state=(j,num)
                if state not in index:
                    index[state]=len(states)
                    states.append(state)
                dest=index[state]
            result.append((i,dest,None,move))
    return len(states),result

def shortwalks(edges):
    """Every complete walk with 5 or 6 leaves, including any repeated states."""
    adj=defaultdict(list)
    for i,j,_,move in edges:adj[i].append((j,move))
    def rec(i,n,walk):
        for j,move in adj[i]:
            size=n+1+move[7]
            if size>6:continue
            path=walk+(move,)
            if j<0:
                if size>=5:yield path
            else:
                yield from rec(j,size,path)
    for i in range(3):yield from rec(i,1,())

def cost(p,sites,move,corr):
    # corr=(D,A,B). G=D F+A phi(0)-B phi(1), each coefficient nonnegative.
    D,A,B=corr
    assert D>0 and A>=0 and B>=0
    b,c=sites
    def price(h,v):
        return D*dot(force(p,h),v)+A*phi(p,h,0,v)-B*phi(p,h,1,v)
    h,j,s,old,first,l,z,new,d,end=move
    V=plus(mul(z-s,b),mul(d,c))
    return -price(h,V)-new*price(l-side(z),c)-(1+new)*D*alpha

def scaled(x,d=I):
    return d,d*max(x,Z),d*max(-x,Z)

def weights(edges,p,sites,a,b,c0,c1):
    start=sites(a)
    end=sites(b)
    result=[]
    for i,j,_,move in edges:
        left=cost(p,start,move,c0)
        right=cost(p,end,move,c1)
        cross=(cost(p,start,move,c1)+cost(p,end,move,c0))/2
        result.append((i,j,(left,cross,right),move))
    return result

def verify(n,E,j,entry):
    assert type(entry)is list and len(entry)==n+1
    def read(x):
        if x is None:return None
        assert type(x)is list and len(x)==3 and all(type(a)is int for a in x)
        assert x[2]>0
        return R(*x)
    pi=list(map(read,entry))
    assert all(t is not None for t in pi[:-1])
    assert all(t==0 for t in pi[:3])
    assert pi[-1] is None or pi[-1]>=0
    for u,v,w,_ in E:
        assert pi[v] is not None and pi[v]<=pi[u]+w[j]
    return pi[-1]

def geometry():
    """Check the linear parameterization, masks and normalized cost identities."""
    def N(v):
        x,y=map(abs,v)
        return max(x,y)+q*min(x,y)
    basis=[(1,0),(u,u),(0,1),(-u,u),(-1,0),(-u,-u),(0,-1),(u,-u)]
    for sites,zs in ((generators,(Z,q/2)),(alternate,(Z,(1-u)/2))):
        differences=[]
        for t in zs:
            b,c=sites(t)
            differences.append((b,c,plus(b,mul(-1,c))))
            assert -c[0]==(I/2+t if sites==generators else I/2-t)
            assert c[1]==1+q*c[0]
            assert all(N(x)==1 for x in differences[-1])
            assert c[1]>=-c[0]>0
            assert (c[1]==-c[0])==(sites==generators and t==q/2)
        # The norm is convex. A common unit supporting functional at both ends
        # of each affine displacement proves equality throughout the interval.
        supports=[(x-q*y,y+q*x) for x,y in basis]
        assert all(max(dot(z,b0)for b0 in basis)==1 for z in supports)
        for v0,v1 in zip(*differences,strict=True):
            assert any(dot(f,v0)==dot(f,v1)==1 for f in supports)
    assert generators(0)==alternate(0)
    assert 1/(4*(2+r)+r-2)<q/5<q/4
    for x in (Z,q/5,q/4):
        assert 1+u-(1+r)*x+2*r*x*x-(2+(2-3*r)*x)*alpha==2*r*(x-q/5)*(x-q/4)
    for p,mask in frames():
        for sites,t in ((generators,q/2),(alternate,(1-u)/2)):
            b,c=sites(t)
            normal=c[1],-c[0]
            for lam in (0,1):
                for index in range(6):
                    f=vector(p,index,lam)
                    if dot(f,(1-q/2,I/2))*side(mask[index])>0:
                        assert dot(f,normal)*side(mask[index])>=0
    print('Two affine orientation sectors and supporting directions checked.')

def main():
    geometry()
    path=Path(__file__).with_name('chains.json')
    build='--build' in sys.argv
    data={} if build else json.loads(path.read_text(encoding='ascii'))
    keys=set()
    totals=[0,0,0]
    def test(key,n,E,degrees):
        assert key not in keys
        keys.add(key)
        totals[0]+=n;totals[1]+=len(E)
        if build:data[key]=[potentials(n,E,j)for j in degrees]
        assert len(data[key])==len(degrees)
        y=[verify(n,E,j,row)for j,row in zip(degrees,data[key],strict=True)]
        print(key,'states',n,'arcs',len(E),'sink',y,flush=True)
        return y

    for p,mask in frames():
        tag=str(p)+'-'+''.join(map(str,mask))
        # Middle interval. Use the original positive-parameter graph.
        V,E=graph(p,mask,Z,q/4)
        x=(Z,Z,-4*m/5,6*m/5)[p]
        c=scaled(x)
        a,b=q/5,q/4
        if p in (2,3):
            short=list(shortwalks(E))
            assert len(short)==6
            totals[2]+=len(short)
            print('small',tag,len(short),flush=True)
            for path0 in short:
                def valid(coeff):
                    y=[sum(cost(p,generators(t),v,coeff)for v in path0)
                       for t in (a,b)]
                    return min(y)>=0 and max(y)>0
                assert valid(scaled(Z)) or valid(scaled(-2*m))
            n,E=lift(E,7)
        else:n=len(V)
        W=weights(E,p,generators,a,b,c,c)
        y=test('M-'+tag,n,W,(0,2))
        assert y[0] is None or y[0]>0

        # Upper part of the first orientation sector.
        a,b=q/4,q/2
        c0=scaled((q/10,-2*m,-4*m/5,6*m/5)[p])
        c1=scaled((q/10,-m,Z,2*m)[p],R(5)/4 if p==2 else I)
        V,E=graph(p,mask,a,b,chain=generators)
        n,E=lift(E,5)
        W=weights(E,p,generators,a,b,c0,c1)
        y=test('H-'+tag,n,W,(0,1,2))
        assert y[2] is None or y[2]>0

        # The other orientation sector.
        a,b=Z,(1-u)/2
        c0=scaled((2*m,Z,-m,Z)[p])
        c1=scaled((6*m/5,Z,-6*m/5,-q/10)[p])
        V,E=graph(p,mask,a,b,chain=alternate)
        n,E=lift(E,5)
        W=weights(E,p,alternate,a,b,c0,c1)
        y=test('A-'+tag,n,W,(0,1,2))
        assert y[0] is None or y[0]>0
        assert y[2] is None or y[2]>0 or p==3

    # At the alternate endpoint, frame 3 at lambda=1 is also frame 0 at 0.
    assert all(vector(3,i,1)==vector(0,i+2,0)for i in range(6))
    assert keys==set(data) and len(keys)==15
    assert totals==[557,934,12]
    if build:path.write_bytes((json.dumps(data,separators=(',',':'),sort_keys=True)+'\n').encode('ascii'))
    print('Checked both orientation sectors and all counter bounds.')

if __name__=='__main__':main()
