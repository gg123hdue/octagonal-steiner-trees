"""All equality classes for L = Q < T and exact lengths in Q(sqrt(2)).
Uses the supplied chart atlas. Without arguments, print the 23-set example.
Pass seven positive lengths, each rational or a:b:d for (a+b*sqrt(2))/d.
Append --full for all coordinates and arm lengths.
"""
from ordinary import *
from show_equal import parse
def peak23():
    a=(6-r)/4;b=(13-2*r)/8
    return o,a,a,b,b,b,2*o
def peak8():
    return (o,(111+84*r)/199,(238+8*r)/199,(578-9*r)/398,(-1350+1361*r)/398,(274+245*r)/398,2*o)

def canonical_set(P0):
    L=[]
    for i in range(8):
        for j in (1,-1):
            v=sorted(rotate((x,j*y),i)for x,y in P0)
            L.append(tuple(sub(y,v[0])for y in v))
    v=min(L)
    return v,L.count(v)
def solve(x):
    if len(x)!=7 or x[0]<=0 or any(a>b for a,b in zip(x,x[1:])):
        raise ValueError('Use seven nondecreasing positive lengths.')
    d0,K,Q=qval(x)
    T=min(dot(y,d0)for y in allsplit())
    L=min(dot(y,x)for y in A)
    if L!=Q or Q>=T:raise ValueError(f'This note requires L = Q < T. Found L={L}, Q={Q}, T={T}.')
    atlas=json.loads((ROOT/'ordinary-atlas.json').read_text(encoding='ascii'))
    m=sum(1<<j for j,v in enumerate(d0)if v>0)
    seen={}
    for tag,d,h,s in atlas:
        if m!=s:continue
        tag,d,h=tuple(tag),tuple(d),tuple(h)
        Y,X=equations(tag,d,h)
        lengths=tuple(dot(a,d0)for a in Y)
        if sum(lengths)!=L or min(lengths)<=0:continue
        P0=points(tuple(dot(a,d0)for a in X))
        D=[[norm(sub(a,b))for b in P0]for a in P0]
        if any(D[a][b]<x[k]for (a,b),k in zip(PAIRS,tag)):continue
        for v in range(8):
            for i in range(8):
                for j in range(8):
                    D[i][j]=min(D[i][j],max(D[i][v],D[v][j]))
        assert tuple(D[i][j]for i,j in PAIRS)==tuple(x[k]for k in tag)
        sig,aut=canonical_set(P0)
        seen.setdefault(sig,(tag,d,h,P0,lengths,aut))
    assert seen
    return Q,T,list(seen.values())
def runquery(args):
    if args in (['-h'],['--help']):print(__doc__);return
    full='--full'in args
    args=[a for a in args if a!='--full']
    try:
        if not args or args==['peak23']:x=peak23()
        elif args==['peak8']:x=peak8()
        else:x=tuple(map(parse,args))
        Q,T,C=solve(x)
    except (ValueError,ZeroDivisionError)as ex:raise SystemExit(str(ex))from None
    print('r = sqrt(2)')
    print('x =',x)
    print('L = Q =',Q,' T =',T)
    print('Distinct equality classes =',len(C))
    for i,(tag,d,h,P0,lengths,aut)in enumerate(C,1):
        print(f'{i:2d}', 'history',''.join(map(str,tag)),'leaves',''.join(map(str,d)),'stabilizer order',aut)
        if full:
            for j,v in enumerate(P0):print('  p'+str(j),'=',v)
            for p,v in zip(methods(d,h)[1],lengths):
                print('  arm',''.join(map(str,p)),'=',v)
if __name__=='__main__':runquery(sys.argv[1:])
