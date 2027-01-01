"""Finite checks for the terminal recovery theorem.

Run beside network_check.py with assertions enabled. The all-size proof
is in the paper. Here we verify the contact gap over all 64 frames,
the model and numerical margins, the four sharp examples and
several induced grid assemblies.
All geometric arithmetic takes place in the ordered field Q(sqrt(2)).
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from network_check import (
    Q, V, p, nodes, O, b, c, zero, one, two, r, u, q, half, quarter,
    actions, arm,
)

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


xi=(one+r)*quarter
beta=(two+r)*quarter
alpha=(Q(7)+r)*Q(F(1,10))
U=b+c*two
V0=b-c*two


def inv(z):
    s=Q(z.a,-z.b)
    return s*Q(F(1)/(z*s).a)


def contacts():
    rays={i:[x-p[i] for x in p if (x-p[i]).norm()==one] for i in (1,2)}
    exceptions=[]
    for i,j,act in product((1,2),(1,2),actions()):
        threshold=min((x-act(y)).norm() for x in rays[i] for y in rays[j])
        if threshold>u:
            assert (i,j)==(1,1)
            assert act(b)==-b and act(c)==-c
            assert threshold==one
            exceptions.append((i,j))
    assert exceptions==[(1,1)]
    v,w=p[0]-p[1],p[1]-p[3]
    assert (v-w).norm()==one and (v-w*half).norm()==(one+u)*half
    print("PASS ordinary-ray attachments, 64 frames and one exception")


def constants():
    assert [z.norm() for z in arm]==[half,half,quarter,quarter,half,half]
    assert [(y-x).norm() for x,y in zip(nodes,nodes[1:])]==[xi,half,xi]
    assert nodes[3]-nodes[0]==V(-beta,half+beta)
    assert two+u==max((x-y).norm() for x,y in product(p+nodes,repeat=2))
    assert Q(4)*u>two and Q(12)*u>Q(6) and Q(16)*u>Q(9)
    base=Q(2**17)
    assert base*Q(F(1,256))-Q(9)>base*Q(F(1,512))
    assert base*Q(F(1,8))-base*Q(F(1,128))-one>base*Q(F(1,10))
    assert base*Q(F(1,64))+two<(one-two*q)*base*Q(F(1,10))
    assert base*quarter-Q(32)>Q(F(2,5))*xi*base
    assert Q(80)+two*base*Q(F(1,1024))<base*Q(F(1,256))
    assert Q(F(1,256))<Q(F(2,5))*(one-u)
    assert (base*half-Q(32))*inv(xi)-base*Q(F(1,512))*inv(one-u)>xi*base+Q(32)
    assert Q(6)*inv(u)<Q(17)*half
    assert Q(20)*u>two*r
    assert one+(two+u)*max(base,Q(2**10)*(Q(64)*(two+u)+two))<Q(2**19)
    assert Q(16)<Q(27)*xi
    assert u*(half+two*beta)>Q(3)*half
    assert one+q*q+Q(F(2,3))<two
    assert r+Q(F(1,3))<two and inv(two*beta)==one-q
    assert U.norm()+V0.norm()<Q(F(23,5))
    turn=lambda x:V(u*(x.x+x.y),u*(x.y-x.x))
    for x,f in [(b,V(q,one)),(c,V(-q,one)),(b-c,V(one,q))]:
        assert f.dot(x)==x.norm()==one
        assert all(not f.dot(turn(y))<zero for y in p)
    for x in p[1:]:
        assert zero<min(V(q,one).dot(x),V(-q,one).dot(x))
    assert max(U.norm(),V0.norm())<Q(3) and abs(U.det(V0))>two
    assert one+Q(20)*alpha+Q(18)<Q(39)
    assert min((nodes[0]*half-x).norm() for x in p)==quarter
    print("PASS model lengths, separations and numerical margins")


def grid(z):
    d=inv(U.det(V0))
    return z.det(V0)*d, U.det(z)*d


def floorq(z):
    lo,hi=-1,1
    while z<Q(lo):
        lo*=2
    while not z<Q(hi):
        hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if z<Q(mid):
            hi=mid
        else:
            lo=mid
    return lo


def raster(a,b0):
    times={zero,one}
    for x,y in zip(a,b0):
        if x==y:
            continue
        invstep=inv(y-x)
        for k in range(floorq(min(x,y))+1, floorq(max(x,y))+1):
            times.add((Q(k)-x)*invstep)
    ordered=sorted(times)
    events=times | {(s+t)*half for s,t in zip(ordered,ordered[1:])}
    out=[]
    for t in sorted(events):
        at=tuple(x+(y-x)*t for x,y in zip(a,b0))
        v=tuple(map(floorq,at))
        if out:
            u0=out[-1]
            if v==u0:
                continue
            assert all(abs(x-y)<=1 for x,y in zip(v,u0))
            if all(x!=y for x,y in zip(v,u0)):
                out.append((v[0],u0[1]))
        out.append(v)
    return out


def grid_example(j):
    units=[(p[i],nodes[k]) for i,k in enumerate((0,0,1,2,3,3))]
    units.extend(zip(nodes,nodes[1:]))
    graph=defaultdict(set)
    for x,y in units:
        path=raster(grid(x*Q(j)),grid(y*Q(j)))
        assert not (x-y).norm()*Q(4*j)+two<Q(len(path)-1)
        for a,b0 in zip(path,path[1:]):
            graph[a].add(b0)
            graph[b0].add(a)
    assert len(graph)<=39*j
    seen={next(iter(graph))}
    todo=list(seen)
    doubled={(2*a,2*b) for a,b in graph}
    for a in todo:
        for b0 in sorted(graph[a]):
            if b0 not in seen:
                seen.add(b0)
                todo.append(b0)
                doubled.add((a[0]+b0[0],a[1]+b0[1]))
    assert len(seen)==len(graph)
    assert len(doubled)==2*len(graph)-1
    edge_count=sum((a+1,b) in doubled for a,b in doubled)
    edge_count+=sum((a,b+1) in doubled for a,b in doubled)
    assert edge_count==len(doubled)-1
    sites={(a+b+i,2*(a-b)+l) for a,b in doubled for i,l in product(range(2),range(3))}
    assert len(sites)==5*len(doubled)+1
    print("PASS induced grid tree at j =", j, "blocks", len(doubled), "sites", len(sites))


def sharp():
    # At index 2, a neighbouring block has exactly one admissible frame.
    dirs=lambda i:[x-p[i] for x in p if (x-p[i]).norm()==one]
    G=lambda x:V(u*(x.x-x.y),-u*(x.x+x.y))
    exceptions=[]
    for i,act in product(range(3),actions()):
        threshold=min((x-act(y)).norm() for x in dirs(2) for y in dirs(i))
        if not threshold<one:
            assert i==0 and act(b)==G(b) and act(c)==G(c)
            exceptions.append((i,))
    assert exceptions==[(0,)]
    for x,y in [(p[0]-p[2],G(p[1])),(G(p[1]),p[0]-p[2])]:
        assert x.norm()==y.norm()==(x-y).norm()==one
        assert (x-y*half).norm()<one
    assert (p[2]+G(nodes[3])).x==-(Q(3)+Q(5)*r)*quarter
    bound=Q(8)*inv(two+Q(3)*r)
    rho=(Q(27)*r-Q(25))*Q(F(1,7))
    assert bound==two*inv(u*(half+two*beta))
    assert rho==Q(3)*q+bound*half and rho<two
    assert max(r+Q(F(2,5)),one+q*q+bound*half,r+bound*quarter)<rho
    assert r-(one-q)*(one-u)==one+two*q*(one-u)==Q(3)*q
    assert q*(beta+u*half)==half and V(q,one).dot(p[2])==half
    data=[
        (one+u, V(u*half,-(one+Q(3)*u)*half), one),
        ((Q(11)+r)*Q(F(1,7)), V(Q(3)*r-two,-Q(3)-Q(6)*r)*Q(F(1,7)),
         (two+Q(4)*r)*Q(F(1,7))),
        ((Q(17)+Q(42)*r)*Q(F(1,41)), V(Q(24)-r,-Q(60)-Q(59)*r)*Q(F(1,82)),
         (Q(4)+Q(34)*r)*Q(F(1,41))),
        (rho,V(one-u,one-u-r-bound*half),bound),
    ]
    k1,k2,k3,k4=[a[0] for a in data]
    assert one<k1<k2<k3<k4
    assert max(one+q*q+q*bound*half,one+q*r,
               one+q*q+bound*quarter,r+Q(F(1,5)),one+bound*half)<k1
    assert Q(3)*q+(one+Q(3)*q)*inv(Q(3)+r)<k2
    m=Q(4)*inv(Q(3)+r)
    assert q<m<one and one-m<q*(m-q)
    assert k2==m*(one+r)-q
    assert k3*r==two+u*(Q(3)+k3)*inv(Q(4)+r)
    assert k4==Q(3)*q+bound*half
    print("PASS five local constants and the forced equal scales at index 2")
    for degree,(rho,start,rate) in enumerate(data,1):
        witness(degree,rho,start,rate)


def witness(degree,rho,start,bound):
    dirs=lambda i:[x-p[i] for x in p if (x-p[i]).norm()==one]
    swap=lambda z:V(z.y,z.x)
    reflect=lambda z:V(-u*(z.x+z.y),u*(z.y-z.x))
    attached={
        1:(Q(F(4,5)),Q(F(-2,5)),swap),
        4:(one,Q(F(-2,3)),lambda z:-swap(z)),
        5:(Q(F(1,10)),-half if degree==2 else Q(F(-9,10)),reflect),
    }
    attached=dict(list(attached.items())[4-degree:])
    coords,velocity,inc,rays={},{},defaultdict(set),defaultdict(list)
    scales={}
    def block(key,ids,origin,drift,level,rate,R):
        scales[key]=(level,rate)
        for ident,z in zip(ids,p+nodes):
            v=origin+R(z)*level
            h=drift+R(z)*rate
            assert coords.setdefault(ident,v)==v
            assert velocity.setdefault(ident,h)==h
        for site in ids[:6]:
            inc[site].add(key)
            inc[key].add(site)
        for i,j in [(k,j+6) for k,j in enumerate((0,0,1,2,3,3))]+[(6,7),(7,8),(8,9)]:
            x,y=ids[i],ids[j]
            w=coords[y]-coords[x]
            w=w*inv(w.norm())
            assert w.det(velocity[y]-velocity[x])==zero
            assert not one<abs(w.det(velocity[x]))
            rays[x].append(w)
            rays[y].append(-w)

    for s in (1,-1):
        ids=['O']+[(s,0,i) for i in range(1,10)]
        block((s,0),ids,O,start,one,bound*Q(s),lambda z:z*Q(s))
        for i,(size,rate,A) in attached.items():
            start_id=ids[i]
            labels=[start_id]+[(s,i,h) for h in range(1,10)]
            block((s,i),labels,coords[start_id],velocity[start_id],
                  size,rate*Q(s),lambda z:A(z)*Q(s))

    assert len(scales)==2*degree and len(coords)==18*degree+1
    assert velocity['O'].norm()==rho==max(v.norm() for v in velocity.values())
    assert all(len(R) in (1,2,3) for R in rays.values())
    assert sum(len(R)==1 for R in rays.values())==8*degree+2
    for site,R in rays.items():
        v=velocity[site]
        if len(R)==1:
            assert not one<v.norm()
        else:
            assert not zero<min(v.dot(w) for w in R)
            assert not max(v.dot(w) for w in R)<zero
    print("PASS",2*degree,"blocks,",18*degree,"edges,",8*degree+2,"leaves and visibility")

    normals=[V(x,y) for x,y in product((one,-one,q,-q),repeat=2) if abs(x)!=abs(y)]
    if degree==4:
        # A maximizing site must be shared. The three central neighbours
        # per side cannot be leaves either. If the total number of blocks
        # is eight, each exterior block contributes exactly five leaves.
        assert [ (start+v*bound).norm() for v in (p[1],p[4],p[5]) ]==[
            (Q(51)-Q(31)*r)*Q(F(1,7)), (Q(5)+Q(3)*r)*Q(F(1,7)), Q(3)-r]
        assert min((start+p[i]*bound).norm() for i in (1,4,5))>one
        assert sum(act(start) in (start,-start) for act in actions())==2

        def feasible(i,j,F0):
            if any((x-F0(y)).norm()<one for x in dirs(i) for y in dirs(j)):
                return False
            lo,hi=None,None
            for h in range(6):
                if h==j:
                    continue
                for f in normals:
                    a=f.dot(start+p[i]*bound)
                    b0=f.dot(F0(p[h]-p[j]))
                    if b0==zero:
                        if one<a:
                            return False
                        continue
                    w=(one-a)*inv(b0)
                    if zero<b0:
                        if hi is None or w<hi:
                            hi=w
                    elif lo is None or lo<w:
                        lo=w
            assert lo is not None and hi is not None
            return not hi<lo

        for i,(_,_,F0) in attached.items():
            allowed=[(j,act(b),act(c)) for j,act in product(range(3),actions())
                     if feasible(i,j,act)]
            assert allowed==[(0,F0(b),F0(c))]
        print("PASS minimum eight-block incidence pattern and orientations, 3 x 48 tests")

    terminals=[site for site in inc if site not in scales]
    assert len(terminals)==10*degree+1
    count=0
    for i,first in enumerate(terminals):
        paths={first:()}
        todo=[first]
        for vertex in todo:
            for z in inc[vertex]:
                if z not in paths:
                    paths[z]=paths[vertex]+((z,) if z in scales else ())
                    todo.append(z)
        assert len(paths)==12*degree+1
        for last in terminals[i+1:]:
            path=paths[last]
            assert path
            pad=(1,0 if degree==1 else 5,5)
            if pad in (first,last) and len(path)>1:
                assert max(scales[z][0] for z in path)<(coords[last]-coords[first]).norm()
            a,b0=coords[last]-coords[first],velocity[last]-velocity[first]
            def clears(f,t):
                h=f.dot(a+b0*t)
                return all(not h<scales[key][0]+t*scales[key][1] for key in path)
            assert any(clears(f,zero) and clears(f,Q(F(1,100))) for f in normals)
            count+=1
    assert count==5*degree*(10*degree+1)
    print("PASS chain endpoint margins and",count,"site pairs on [0,1/100]")


if __name__=="__main__":
    contacts()
    sharp()
    constants()
    for j in (1,7,40,80,151):
        grid_example(j)
