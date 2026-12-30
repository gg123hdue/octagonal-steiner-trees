"""Exact equality classes of eight-terminal lists whenever Q < T.
Pass seven positive nondecreasing lengths. Each may be an integer,
a fraction, or a:b:d for (a+b*sqrt(2))/d. Add --full for coordinates.
Named cases: gap12 (default), gap7, peak23 and peak8.
"""
from show_ordinary import *

def gap12():
    a,b,c,d=(R(-7903,7049,943),R(-8513,7847,943),R(-8181,7895,943),R(-2999,4520,943))
    return o,a,b,c,d,d,4*o
def gap7():
    return (o,R(-7125,5969,601),R(-7563,6507,601),R(-7521,6653,601),
            R(-6572,7691,1202),R(-7433,8304,1202),4*o)
def ordinary_cases(x,d0,Q):
    atlas=json.loads((ROOT/'gap-atlas.json').read_text(encoding='ascii'))
    s=sum(1<<i for i,a in enumerate(d0)if a>0)
    for j,(tag,d,h,m)in enumerate(atlas):
        if s!=m:continue
        tag,d,h=tuple(tag),tuple(d),tuple(h)
        Y,X=equations(tag,d,h)
        a=tuple(dot(y,d0)for y in Y)
        if sum(a)!=Q or min(a)<=0:continue
        P0=points(tuple(dot(y,d0)for y in X))
        if any(norm(sub(P0[i],P0[k]))<x[j0]for (i,k),j0 in zip(PAIRS,tag)):continue
        yield f'N{j+1:02d}',tag,d,h,P0,a
def star_cases(x,d0,Q,i):
    leaf=tuple(info(star)[0])
    heading=tuple(h.get(e,-1)for e in PAIRS)
    S,P,L,E0,C=methods(leaf,heading)
    for name,t in target(i).items():
        if i==41 and name!='A':continue
        H0=matrix(x,t);W=price(H0)
        if W>Q:continue
        tag=tuple(x.index(a)for a in H0)
        for j in ((2,3)if i==43 else (2,)):
            if aval(t,x,j)>Q:continue
            p=add(center(H0),mul(Q-W,dirs()[2 if j==2 else 1]))
            A0=tuple(dot(proj(*e,k),p)for e,k in E0)
            a=tuple(dot(y,A0)for y in C)
            assert all(dot(c,a)==z for c,z in zip(L,p))
            assert min(a)>0 and sum(a)==Q
            yield name+str(j),tag,leaf,heading,points(p),a
def gap_cases(x,d0,Q,L):
    i,=[j for j in G if dot(A[j],x)==L]
    yield from ordinary_cases(x,d0,Q)
    yield from star_cases(x,d0,Q,i)
def unsplit(x):
    if len(x)!=7 or x[0]<=0 or any(a>b for a,b in zip(x,x[1:])):
        raise ValueError('Use seven nondecreasing positive lengths.')
    d0,M,Q=qval(x)
    T=min(dot(y,d0)for y in allsplit())
    L=min(dot(y,x)for y in A)
    if Q>=T:raise ValueError(f'This classification requires Q < T. Found L={L}, Q={Q}, T={T}.')
    if L==Q:
        a,b,ordinary=solve(x)
        assert (a,b)==(L,T)
        return L,Q,T,[('disk',*u)for u in ordinary]
    seen={}
    for name,tag,d,h,p,lengths0 in gap_cases(x,d0,Q,L):
        D=[[norm(sub(a,b))for b in p]for a in p]
        for k in range(8):
            for i in range(8):
                for j in range(8):D[i][j]=min(D[i][j],max(D[i][k],D[k][j]))
        assert tuple(D[i][j]for i,j in PAIRS)==tuple(x[j]for j in tag)
        sig,aut=canonical_set(p)
        assert aut==1
        seen.setdefault(sig,(name,tag,d,h,p,lengths0,aut))
    assert seen
    return L,Q,T,list(seen.values())
def run(args):
    full='--full'in args
    args=[a for a in args if a!='--full']
    if args in (['-h'],['--help']):print(__doc__);return
    samples=dict(gap12=gap12,gap7=gap7,peak23=peak23,peak8=peak8)
    try:
        if not args:x=gap12()
        elif len(args)==1 and args[0]in samples:x=samples[args[0]]()
        else:x=tuple(map(parse,args))
        L,Q,T,C=unsplit(x)
    except (ValueError,ZeroDivisionError)as ex:raise SystemExit(str(ex))from None
    print('r = sqrt(2)')
    print('x =',x)
    print('L =',L,' Q =',Q,' T =',T)
    print('Distinct equality classes =',len(C))
    for i,(name,tag,d,h,P0,a,aut)in enumerate(C,1):
        print(f'{i:2d}',name,'history',''.join(map(str,tag)),'leaves',''.join(map(str,d)),'stabilizer order',aut)
        if full:
            for j,v in enumerate(P0):print('  p'+str(j),'=',v)
            for p,v in zip(methods(d,h)[1],a):
                print('  arm',''.join(map(str,p)),'=',v)
if __name__=='__main__':run(sys.argv[1:])
