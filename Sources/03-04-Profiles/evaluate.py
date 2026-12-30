"""Exact eight-site formulas and constructions. In printouts r=sqrt(2)."""
from price_tables import *
from metric import V,O,norm
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
from decimal import Decimal,localcontext
import argparse,sys
Y=(12+4*r,30-r,38-r,38-r,38-r,57-2*r,57-2*r)
def readnum(s):
    try:
        if ':' in s:
            a,b,d=map(int,s.split(':'))
            if not d:raise ValueError
            return R(a,b,d)
        v=Fraction(s)
        return R(v.numerator,0,v.denominator)
    except (ValueError,ZeroDivisionError):
        raise argparse.ArgumentTypeError('expected a rational or a:b:d for (a+b*sqrt(2))/d')
def show(v):
    with localcontext() as ctx:
        ctx.prec=max(32,2*max(len(str(k))for k in (v.a,v.b,v.d))+19)
        w=(Decimal(v.a)+v.b*Decimal(2).sqrt())/v.d
        return '{}   ({:.13g})'.format(v,w)
def value(rows,vector):
    return min(max(dot(v,vector)for v in row)for row in rows)
def formula(x,y=None):
    assert len(x)==7 and min(inc(x))>=0
    f=[dot(v,x)for v in F];L=min(f)
    Q=value(plane_rows(),x);T=None
    if y is not None:
        assert len(y)==7 and min(inc(y))>=0 and min(sub(x,y))>=0
        T=value(joint_rows(),x+y)
        assert L<=T<=Q
    assert L<=Q
    if L<Q:assert f.count(L)==1 and f.index(L) in Slots
    return L,Q,T,tuple(i for i,t in enumerate(f)if t==L)
def losses(x,s):
    """Use every affordable two-list entry, without symbolic reduction."""
    L,Q,_,_=formula(x)
    assert L<=s<=Q
    if s==Q:return z,z
    values=[]
    for key in KEYS:
        w,g,k=raw(*key)
        if dot(w,x)<=s:
            a=(dot(g,x)-s)/a0[key[2]]
            assert 0<a<x[k-1]
            values.append((a,a/x[k-1]))
    absolute,relative=map(min,zip(*values))
    assert absolute>=(3+r)*(Q-s)
    for y in [tuple(max(z,t-absolute)for t in x),mul(1-relative,x)]:
        assert value(joint_rows(),x+y)==s
    return absolute,relative
@lru_cache(None)
def drawings():
    src=ROOT/'source'
    A=json.loads((src/'upper.json').read_text(encoding='ascii'))['drawings']
    B=json.loads((src/'switch.json').read_text(encoding='ascii'))
    ans=[]
    for i,j,t,arcs,links,*_ in A+[(i,j,-1,*rest)for i,j,*rest in B]:
        rows=[(a,b,d,coeff(s))for a,b,d,s in arcs]
        ans.append(((i,j,t),rows,add(*(c for a,b,d,c in rows))))
    return ans
def mst(Y0):
    p=list(range(8))
    t=[]
    for d,a,b in sorted((norm(sub(Y0[a],Y0[b])),a,b)for a,b in combinations(range(8),2)):
        if p[a]==p[b]:continue
        t.append(d)
        p=[p[a] if h==p[b] else h for h in p]
    assert len(t)==7
    return tuple(t)
def plan(x):
    """Return one exact plane realization, checking it directly."""
    Q=value(plane_rows(),x)
    for tag,edges,price in drawings():
        if dot(price,x)!=Q:continue
        arms=[(a,b,d,dot(c,x))for a,b,d,c in edges]
        if min(l for a,b,d,l in arms)<0:continue
        P={0:O}
        for _ in arms:
            for a,b,d,l in arms:
                if a in P:P[b]=add(P[a],mul(l,V[d]))
                if b in P:P[a]=sub(P[b],mul(l,V[d]))
        assert len(P)==len(arms)+1
        if mst(P)!=x:continue
        assert all(sub(P[b],P[a])==mul(l,V[d]) for a,b,d,l in arms)
        assert sum(l for a,b,d,l in arms)==Q
        return tag,[P[i]for i in range(8)],arms
    raise AssertionError('No plane drawing.')
def records(x,y):
    """All optimal (intrinsic demand, developed positions, order) below Q."""
    import deficit as f
    L,Q,s,I=formula(x,y)
    assert L<=s<Q
    i,=I
    A=f.allrefs(i)
    if i==41:A={'A':A['A']}
    solutions={}
    for n,t in A.items():
        H=f.matrix(x,t)
        W=f.price(H)
        if W>s:continue
        p0=f.center(H)
        b=H[f.PAIRS.index((1,3))]
        y0=y[x.index(b)]
        for j in ((1,2)if i==40 else (2,3)):
            p=add(p0,mul(s-W,f.dirs()[f.idx(j)]))
            if dot(f.proj(1,3,j),p)<y0:continue
            P=f.points(p)
            dist=tuple(norm(sub(P[a],P[b]))for a,b in f.PAIRS)
            for pair,d,h in zip(f.PAIRS,dist,H,strict=True):
                if pair==(1,3):assert y0<=d<h
                else:assert d>=h
            lengths=f.lengths(p)
            assert min(lengths)>0 and sum(lengths)==s and f.position(lengths)==p
            if (H,p)in solutions:continue
            solutions[H,p]=(n,j,P,lengths,H)
    assert 1<=len(solutions)<=(2 if i==41 else 4)
    return list(solutions.values())

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--x',type=readnum,nargs=7,default=Y,help='ordered nonnegative entries, default Y')
    p.add_argument('--y',type=readnum,nargs=7,help='ordered nonnegative entries <= x')
    g=p.add_mutually_exclusive_group()
    g.add_argument('--fraction',type=readnum,default=z,help='u in [0,1] for s=L+u(Q-L), default zero')
    g.add_argument('--budget',type=readnum,help='use actual s instead')
    p.add_argument('--plane',action='store_true',help='display one realization of Q')
    p.add_argument('--records',choices=['joint','absolute','relative'],help='optimal records below Q')
    # A negative rational coefficient in a:b:d is not an option.
    args=[' '+v if v.startswith('-')and ':'in v else v for v in sys.argv[1:]]
    a=p.parse_args(args);x=tuple(a.x)
    y=tuple(a.y)if a.y else None
    if min(inc(x))<0:p.error('x must be nonnegative and nondecreasing')
    if y and min(inc(y)+sub(x,y))<0:p.error('need 0 <= y1 <= ... <= y7 and y <= x')
    L,Q,T,I=formula(x,y)
    s=a.budget if a.budget is not None else L+a.fraction*(Q-L)
    if not (0<=a.fraction<=1 and L<=s<=Q):p.error('budget outside [L,Q]')
    print('r = sqrt(2)')
    print('x =',x)
    print('disk  L =',show(L),'  minimizing row(s)',I)
    print('plane Q =',show(Q))
    print('Q-L     =',show(Q-L))
    if L>0:print('percent excess =',show(100*(Q/L-1)),'%')
    if T is not None:print('y =',y,'\nT =',show(T))
    E,D=losses(x,s)
    if Q>L:
        print('budget s =',show(s))
        print('absolute loss =',show(E))
        print('relative loss =',show(D))
    if a.plane:
        code,P,links=plan(x)
        print('plane construction',code,'\nterminals 0 through 7',P)
        print('arcs (start, end, direction index, length)',links)
        if x[0]==0:print('Coincident sites represent zero classes. Contract them for a smaller problem.')
    if a.records:
        if a.records=='joint':
            if y is None:p.error('supply --y to request joint records')
            v=y
        elif a.records=='absolute':v=tuple(max(z,t-E)for t in x)
        else:v=mul(1-D,x)
        if value(joint_rows(),x+v)==Q:
            print('At Q use --plane. The record classification here requires a strict saving.')
            return
        table=records(x,v)
        print(len(table),'optimal record(s) for',a.records)
        for n,j,P,h,d in table:
            print('type',n,'support used',j)
            print('ordered positions',P)
            print('arm lengths in interval order of the companion paper',h)
            print('intrinsic demands in lexicographic pair order',d)
if __name__=='__main__':main()
