"""All-parameter lower bound on two rows of terminals.
Generate the finite graph from geometry. Check a supplied nonnegative-terminal
potential for each Bernstein coefficient and all possible equality transitions.
The optional --build flag reproduces the potentials by finite relaxation.
Only the standard library and quadratic.py are required.
"""
from functools import cache
from pathlib import Path
import sys,json
from quadratic import R,r,q,u,H
if not __debug__:raise RuntimeError("Run without -O")

def pm(k):return (0,1,1,0,-1,-1)[k%6]
def side(s):return 2*s-1
def mul(k,v):return tuple(k*x for x in v)
def plus(*vectors):return tuple(map(sum,zip(*vectors,strict=True)))
def dot(v,w):return v[0]*w[0]+v[1]*w[1]
def det(v,w):return v[0]*w[1]-v[1]*w[0]
def octant(i):
    return ((1,0),(u,u),(0,1),(-u,u),(-1,0),(-u,-u),(0,-1),(u,-u))[i%8]
def turn(p,v):
    c,s=octant(p);x,y=v
    return (c*x-s*y,s*x+c*y)
def vector(p,j,x):
    U=((1,0),(u*x,1-(1-u)*x),(-u,u))
    return turn(p,mul((-1)**(j//3%2),U[j%3]))
def force(p,j):
    f=((1,q*q),(q,1),(r-2,2*q))
    return turn(p,mul((-1)**(j//3%2),f[j%3]))
def phi(p,j,x,v):
    tau=(1+q*x,1,r-q*x)[j%3]
    return tau*det(vector(p,j,x),v)
def omega(j,x):
    return (1-(1-u)*x,(1+q*x)*(1-(1-u)*x),u*(1+q*x))[j%3]
def generators(t):
    return ((R(1)/2-r*t,1-q/2+(2-r)*t),(-R(1)/2-t,1-q/2-q*t))
def price(t):
    D=2+(2-3*r)*t
    B=1+u-(1+r)*t+2*r*t*t
    assert B==D*H+(H-1+2*q*t)*(2+r)*t
    return D,B
def modified(p,h,t,v,limit):
    D,B=price(t)
    if limit:
        assert t==0
        return D*dot(force(p,h),v)
    a,b=((0,0),(0,0),(0,q-4*(2-r)*t),(5*r-7+(14*r-18)*t,0))[p]
    assert a>=0 and b>=0 and D>0 and 0<B<=D*H
    assert p!=2 or b>0
    assert p!=3 or a>0
    return D*dot(force(p,h),v)+a*phi(p,h,0,v)-b*phi(p,h,1,v)

def frames():
    for p in range(4):
        masks=[]
        for x in (R(),R(1)):
            normal=tuple(int(dot(vector(p,h,x),(1-q/2,R(1)/2))>0)for h in range(6))
            for t in (R(),q/4):
                b,c=generators(t)
                m=(c[1],-c[0])
                for j in range(6):
                    assert dot(vector(p,j,x),m)*side(normal[j])>0
            if normal not in masks:masks.append(normal)
        for x in (R(),R(1)/2,R(1)):
            for j in range(6):
                U=vector(p,j,x)
                assert dot(force(p,j),U)==1
                assert phi(p,j,0,U)<=0 and phi(p,j,1,U)>=0
                for h in range(6):
                    assert phi(p,h,x,U)==pm(j-h)*omega(j,x)
                assert plus(force(p,j),force(p,j+2))==force(p,j+1)
                for v in ((1,0),(0,1)):
                    assert phi(p,j,x,v)+phi(p,j+2,x,v)==phi(p,j+1,x,v)
        for m in masks:yield p,m

def cost(p,a,b,move):
    h,j,s,old,first,l,z,new,d,end=move
    def at(t):
        B,C=generators(t)
        diff=plus(mul(z-s,B),mul(d,C))
        w=-modified(p,h,t,diff,b==0)-(1+new)*price(t)[1]
        if new:w-=modified(p,l-side(z),t,C,b==0)
        return w
    y,z1,v=map(at,(a,b,(a+b)/2))
    return (y,z1,2*v-(y+z1)/2)

def graph(p,mask,a,b,depth=2,*,chain=None):
    if chain is None:
        assert a==0 and b in (0,q/4)
        sites=generators
        maxlen=H
    else:
        sites=chain
        maxlen=(7+r)/10
    # Corners in the order (lambda,t)=(0,a),(1,a),(0,b),(1,b).
    corners=((0,a),(1,a),(0,b),(1,b))
    zero=(R(),)*4
    bound=[tuple(maxlen*(1+q*(1-u)/4 if j%3==1 else omega(j,x))
                 for x,t in corners)for j in range(6)]
    @cache
    def projection(j,index):
        return tuple(phi(p,j,x,sites(t)[index])for x,t in corners)
    def cherry(k,z):
        i=k-side(z);j=k+side(z)
        low=mul(pm(j-i),projection(j%6,1))
        high=mul(pm(j-i),projection(i%6,1))
        return (i%6,low),(j%6,high)
    @cache
    def step(move):
        h,j,s,old,first,l,z,new,d,end=move
        residuals=[]
        def edge(kind,w,coef,strict=False):
            residuals.append((w,coef,strict))
            residuals.append((plus(bound[kind%6],mul(-1,w)),-coef,False))
        if not first:edge(j,zero,1,not old)
        if new:
            for kind,L in cherry(l,z):edge(kind,L,0,True)
        def project(i):
            i%=6
            v=plus(mul(z-s,projection(i,0)),mul(d,projection(i,1)))
            if old:
                k,T=cherry(j,s)[1]
                v=plus(v,mul(pm(k-i),T))
            if new:
                k,T=cherry(l,z)[1]
                v=plus(v,mul(-pm(k-i),T))
            return v,0 if first else pm(j-i)
        i=h+3
        if end:
            F,t=project(h)
            residuals.extend(((F,t,False),(mul(-1,F),-t,False)))
            G,v=project(h+1)
            edge(i,G,v,True)
            return residuals,zero,0
        coef=pm(i-l)
        G,v=project(l)
        edge(i,mul(coef,G),coef*v,first)
        G,v=project(i)
        Y,u0=mul(-coef,G),-coef*v
        edge(l,Y,u0,not new)
        return residuals,Y,u0
    def possible(window):
        # Eliminate the first unknown transformed stem X0 in [0,1].
        lower,upper=[(zero,False)],[((R(1),)*4,False)]
        direct=[]
        shift,sign=zero,1
        for move in window:
            slacks,Y,coef=step(move)
            for w,v,strong in slacks:
                z=plus(w,mul(v,shift))
                if v*sign==0:
                    direct.append((z,strong))
                elif v*sign==1:
                    lower.append((mul(-1,z),strong))
                else:
                    assert v*sign==-1
                    upper.append((z,strong))
            shift,sign=plus(Y,mul(coef,shift)),coef*sign
        direct.extend((plus(t,mul(-1,s)),t1 or s1) for t,t1 in upper for s,s1 in lower)
        for (x,y,z,w),strong in direct:
            if chain is not None:
                if max(x,y,z,w)<0 or (strong and max(x,y,z,w)==0):return False
            elif b==0:  # Separate graph at exactly t=0; terminal arms positive.
                assert x==z and y==w
                if max(x,y)<0 or (strong and max(x,y)==0):return False
            elif max(x,y)<=0 and max(z,w)<0:
                return False
        return True

    @cache
    def out(state):
        h,j,s,old,first,K=state
        results=[]
        # Stop only after at least one branch, and only after visiting the right row.
        choices=[]
        if not first and K is not None and mask[(h+3)%6]==0:
            choices.append(((h+3)%6,0,0,True))
        for z in (0,1):
            l=(h+2*side(z))%6
            if mask[l]!=z:continue
            choices.append((l,z,0,False))
            if mask[l-1]==mask[(l+1)%6]==z:choices.append((l,z,1,False))
        for l,z,new,end in choices:
            for d in range(-5,6):
                if z==s:
                    if d<=new:continue
                    L=None if K is None else K+d*side(z)
                else:
                    if K is not None and d-K*side(z)<=new:continue
                    L=d*side(z)
                move=h,j,s,old,first,l,z,new,d,end
                if not possible((move,)):continue
                dest=((h+side(z))%6,l,z,new,False,L)
                results.append((move,dest,cost(p,a,b,move) if chain is None else None))
        return results
    states=[((h,h,0,0,True,None),())for h in range(6) if mask[h]==0]
    ids={s:i for i,s in enumerate(states)}
    edges=[]
    assert len(states)==3
    for i,(state,past) in enumerate(states):
        for move,to,w in out(state):
            history=past+(move,)
            if not possible(history):continue
            k=-1
            if not move[-1]:
                y=(to,history[-depth:] if depth else ())
                if y not in ids:
                    ids[y]=len(states)
                    states.append(y)
                k=ids[y]
            edges.append((i,k,w,move))
    return states,edges

def potentials(n,E,k):
    d=[R() if i<3 else None for i in range(n+1)]
    for _ in range(n+1):
        change=False
        for i,j,w,_ in E:
            if d[i] is None:continue
            if d[j] is None or d[j]>d[i]+w[k]:
                d[j]=d[i]+w[k];change=True
        if not change:break
    assert not change and all(v is not None for v in d[:-1])
    return [None if x is None else [x.a,x.b,x.d]for x in d]

def check(p,n,E,k,record,limit=False):
    assert len(record)==n+1
    def number(row):
        if row is None:return None
        assert len(row)==3 and all(type(y)is int for y in row) and row[2]>0
        return R(*row)
    d=list(map(number,record))
    assert all(v is not None for v in d[:-1])
    assert all(d[i]==0 for i in range(3))
    assert d[-1] is None or d[-1]>=0
    assert all(d[j] is not None and d[j]<=d[i]+w[k] for i,j,w,_ in E)
    if d[-1]!=0:return set()
    assert p in (2,3)
    H=[(i,j,m) for i,j,w,m in E if d[j]==d[i]+w[k]]
    def walk(start,rev):
        seen=set(start)
        while True:
            old=len(seen)
            for i,j,m in H:
                if rev:i,j=j,i
                if i in seen:seen.add(j)
            if len(seen)==old:return seen
    live=walk(range(3),False)&walk([-1],True)
    assert -1 in live
    def compass(i):
        x=1 if p==2 else 0
        return [octant(t) for t in range(8)].index(vector(p,i,x))
    result=set()
    for i,j,m in H:
        if i not in live or j not in live:continue
        h,oldray,s,old,first,ray,z,new,delta,end=m
        assert old==new==0
        if limit:result.add((p,int(first),s,z,delta,int(end)))
        else:result.add((int(first),compass(oldray),compass(ray),delta,z,int(end)))
    return result

def main():
    path=Path(__file__).with_name('strips.json')
    build='--build' in sys.argv
    saved={} if build else json.loads(path.read_text(encoding='ascii'))
    keys=set()
    for limit in (False,True):
        tight=set()
        counts=[]
        for p,mask in frames():
            states,E=graph(p,mask,R(),R() if limit else q/4)
            n=len(states)
            key=('limit-' if limit else '')+str(p)+'-'+''.join(map(str,mask))
            keys.add(key)
            size=1 if limit else 3
            if build:saved[key]=[potentials(n,E,j)for j in range(size)]
            assert len(saved[key])==size
            for j in range(size):
                tight|=check(p,n,E,j,saved[key][j],limit)
            print(key,'vertices',n,'arcs',len(E),flush=True)
            counts.append((n,len(E)))
        if limit:
            assert counts==[(35,62),(4,1),(12,14),(26,30),(27,38)]
            assert tight=={(p,*m) for p in (2,3) for m in [(1,0,1,0,0),(0,1,0,1,1)]}
        else:
            assert counts==[(37,62),(14,18),(25,37),(39,62),(37,62)]
            assert tight=={(1,6,1,0,1,0),(1,5,7,-1,1,0),(0,7,1,1,1,0),(0,1,5,1,0,0),
                           (0,5,1,0,1,0),(0,1,3,1,0,1),(0,1,2,1,1,0),(0,2,5,0,0,1)}
    assert set(saved)==keys and len(keys)==10
    print('Checked ten graphs, all potential inequalities and all tight transitions.')
    if build:path.write_bytes((json.dumps(saved,separators=(',',':'),sort_keys=True)+'\n').encode('ascii'))
if __name__=='__main__':main()
