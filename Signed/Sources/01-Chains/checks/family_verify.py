"""Exact proof of two topology ranks along the entire six-terminal family.
Standard library, Python 3.10+. No numerical solver is used.
"""
from qfield import Q, F, r
from six_exact import require,trees,dual,cost,rhs,matrix
from collections import defaultdict
from pathlib import Path
import json,sys
INF=None
def vecq(z):
    a,b,d=z
    require(all(type(v)==int for v in z) and d>0,"malformed exact number")
    return Q(a,b)/d
def base(k):return [x for x,y in rhs(k)[0]]
X=base(0);Y=[b-a for b,a in zip(base(1),X)]
def vec(t):
    if t is None:return list(map(Q,Y))
    return [x+t*y for x,y in zip(X,Y)]
def at(pair,t):return pair[1] if t is None else pair[0]+pair[1]*t
def after(l,h):return h is None or (l is not None and l<h)
def lower(nd,A):
    d,y=nd
    J,xx=dual(A,0,d,y)
    _,yy=dual(A,1,d,y)
    x=vecq(xx)
    return set(J),(x,vecq(yy)-x)
def upper(A,t,j,supp):
    den,row=j
    require(den>0 and type(den)==int and len(set(i for i,a,b in row))==len(row),"primal shape")
    require(all(i in supp and all(type(z)==int for z in (i,a,b)) and Q(a,b)>0 for i,a,b in row),"primal support")
    for data,goal in zip(A,vec(t)):
        v=sum(data[i]*a for i,a,b in row)
        w=sum(data[i]*b for i,a,b in row)
        require(Q(v,w)==goal*den,'wrong endpoint')
def verify_native(name,data):
    l=Q(0);seq=[];A=matrix(name)
    require(data and len(data)<=180,'empty or excessive interval data')
    for v,d,u,w in data:
        h=vecq(v) if v is not None else None
        require(l is not None and after(l,h),'interval order')
        J,line=lower(d,A)
        for p,s in [(l,u),(h,w)]:upper(A,p,s,J)
        seq.append((l,h,line))
        l=h
    require(l is None,'intervals do not end at infinity')
    return seq
def cases():
    X='AB.ABC.EF'
    Y='AC.ACE.BD CE.ACE.DF'
    U='CE.ACE.BD'
    V='AB.ABC.DF AC.ABC.EF'
    f=(4+2*r,4+3*r); a=(5*r,17-7*r)
    b=(4+2*r,5+2*r);c=(Q(8),2+3*r)
    e=(6+r,5*r)
    return [
       ((16-3*r)/119,U,f,'BD.ABD.CE',(4+2*r,11*r-6)),
       ((8-r)/31,U,f,Y,a),
       (Q(1)/3,Y,a,U,f),
       (Q(1)/2,Y,b,'AB.ABD.CE BD.ABD.EF '+U,f),
       (r/2,Y,b,V,e),
       ((8-2*r)/7,Y,b,X,c),
       ((4+r)/7,X,c,Y,b),
       (Q(2),X,c,V,e),
       (None,X,c,'AB.ABC.DE '+V+' BC.ABC.EF',(5*r,3+3*r))]
def inside(n,a,b):
    return n is not None and a<n and after(n,b)
def cover(data):
    start=Q(0)
    for end,winners,best,runners,nextbest in cases():
        win=set(winners.split());run=set(runners.split())
        require(win<=set(data) and run<=set(data) and not (win&run),'name mix-up')
        mid=start+1 if end is None else (start+end)/2
        for t in (start,mid,end):
            require(at(best,t)<=at(nextbest,t) and (t!=mid or at(best,t)<at(nextbest,t)),'ranks')
        for name,seq in data.items():
            for l,h,f in seq:
                if not after(l,end) or not after(start,h):continue
                a=max(start,l);b=h if end is None else end if h is None else min(end,h)
                expected=best if name in win else nextbest
                if name in win|run:
                    require(f==expected,'claimed topology not tight')
                else:
                    require(f!=nextbest,'missing topology at rank two')
                    for t in (a,b):
                        gap=at(f,t)-at(nextbest,t)
                        require(gap>=0 and (gap>0 or not inside(t,start,end)),('new winner',t,name))
        print('interval',start,'to',end,'counts',len(win),len(run))
        start=end
    require(start is None,'last range')
def knots(data):
    for t in [Q(0)]+[x[0]for x in cases()]:
        d=defaultdict(list)
        for name,seq in data.items():
            z=next(f for l,h,f in seq if h is None or (t is not None and t<=h))
            d[at(z,t)].append(name)
        a,b=sorted(d)[:2]
        print('knot',t,'minimum',a,len(d[a]),'runner-up',b,len(d[b]))
def verify(data):
    allrows={'.'.join(k):verify_native(k,data['.'.join(k)])for k in trees()}
    require(len(data)==len(allrows)==105,'tree count')
    require(sum(map(len,allrows.values()))==454,'native pieces')
    print('All topology values certified:',sum(map(len,allrows.values())),'affine pieces.')
    cover(allrows)
    knots(allrows)
    print('PASS')
if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('family.json')
    verify(json.loads(path.read_text(encoding='ascii')))
