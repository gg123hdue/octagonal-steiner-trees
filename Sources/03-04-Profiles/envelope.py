"""Global paired comparison for the short paper. No optimizer is needed.
Run with python -B -S envelope.py and assertions enabled.
"""
from functools import lru_cache
import plane_equal as p
r,o=p.r,p.o

def regenerate():
    stream=p.possible()
    assert len(stream)==162
    assert len({v for w,x in stream for v in p.sym(w)})==2592
    bodies=p.dirs()[:15]+[p.mul(o/3,v)for v in p.dirs()[15:]]
    rho=tuple(max(p.dot(p.proj(1,3,j),v)for v in bodies)for j in range(8))
    assert rho==(r,(4+3*r)/2,3+r,6*r-4,8-3*r,4+4*r,8+5*r,6+4*r)
    rates=tuple(max(v,3+r)for v in rho)
    @lru_cache(None)
    def rows(t):
        def values(x):
            y=p.matrix(x,t)
            u=p.center(y)
            w=p.price(y)
            d=y[p.PAIRS.index((1,3))]
            return (w,)+tuple(w+(d-p.dot(p.proj(1,3,j),u))/c for j,c in enumerate(rates))
        return tuple(zip(*(values(x)for x in p.U0)))
    allrows=set()
    for tag,weight in stream:
        Z=rows(tuple(map(int,tag)))
        assert Z[0]==weight
        for v in Z[1:]:allrows.add(Z[0]+v)
    assert len(allrows)==1284
    masks={(40,"A"):"123567",(40,"C"):"12",
           (41,"A"):"234",(41,"C"):"2",
           (43,"A"):"234",(43,"C"):"2"}
    low={}
    for (i,h),J in masks.items():
        Z=rows(p.target(i)[h])
        for j in map(int,J):
            low[i,h,j]=Z[0]+Z[j+1]
    assert len(low)==len(set(low.values()))==16
    assert set(low.values())<=allrows
    # Check the full dominance family without trusting a Pareto sweep.
    assert all(any(p.bigger(t,v)for v in low.values())for t in allrows)
    assert all(not p.bigger(v,w)for v in low.values()for w in low.values()if v!=w)
    targets={a+b for a,b in p.targets(p.A,p.G,p.CASES)}
    assert len(targets)==6 and targets<=set(low.values())
    # Every base history is no cheaper than one of the three exceptional forms.
    fi=lambda j:p.suffix(p.A[j])
    assert all(any(p.bigger(v[:7],fi(k))for k in p.G)for v in low.values())
    assert all(rows(p.canonical(k))[0]==fi(k)for k in p.G)
    def blend(t,y,w):return p.add(p.mul(1-t,y),p.mul(t,w))
    def test(label,lam,M):
        assert 0<=lam<=1 and min(M.values())>0 and sum(M.values())==1
        v=low.pop(label)
        assert p.bigger(blend(lam,v[:7],v[7:]),p.add(*(p.mul(u,fi(k))for k,u in M.items())))
    for k,j in {(40,"A",1):57,(40,"A",5):0,(40,"A",6):4,
                (40,"A",7):5,(40,"C",1):57,(41,"A",4):39}.items():
        test(k,o,{j:o})
    test((40,"A",3),o/4,{12:o})
    test((41,"A",3),(44-31*r)/4,{47:(2-r)/8,31:(4-r)/8,37:(1+r)/4})
    t=(27+13*r)/51
    test((43,"A",4),(24-13*r)/102,{30:1-t,49:t})
    v=low.pop((41,"C",2))[:7]
    assert v==p.add(fi(41),p.mul((8-5*r)/7,p.unit(5,7)))
    w=(490-42*r,264+164*r,16+25*r,224-147*r)
    f=(p.B[-1],fi(47),fi(37),p.suffix(p.G[41][1]))
    assert min(w)>0 and sum(w)==994
    assert p.bigger(p.mul(994,v),p.add(*(p.mul(y,x)for y,x in zip(w,f))))
    assert set(low.values())==targets
    assert all(j in (2,3)for i,h,j in low)
    print('Orbit size 2592. 1296 pairs, 1284 distinct, 16 incomparable, six retained.')
    print('Maximum-slope constants',rho)
    print('PASS. Global paired comparison in every numbering and history.')
if __name__=='__main__':regenerate()
