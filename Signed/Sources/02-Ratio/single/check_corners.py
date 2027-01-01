"""The corner-only exception for reflection in the diagonal, source site 2."""
from check_profile import *
CASE=[[188,-20],[124,36],[-141,-19],[37,110],[-76,126],[102,0]]
def run():
    c=Profile(6,2,{'62':CASE})
    c.allowed=corners
    return c
def lower():
    a,b,x,y,m,D=map(tuple,CASE)
    assert all(map(pos,(a,b,D,sub(m,D))))
    c=Check(6,2)
    X=[times(a,v)for v in c.X]
    Y=[plus(times(b,v),scale(16,(x,y)))for v in c.Y]
    assert X[2]==O
    s=mul((32,0),m)
    assert all(any(le(s,dot(p,n))for n in F)for p in Y[:6])
    assert any(all(le(dot(p,n),s)for n in F)for p in Y[:6])
    cost=mul((32,0),D)
    for i in (0,1,3,4,5):
        assert any(all(le(dot(diff(X[i],p),f),cost)for f in F)for p in Y[:6])
    for i in (1,2,3,4,5):
        assert any(all(le(dot(diff(Y[i],p),f),cost)for f in F)for p in X[:6])
    n,d=(-178,126),(-57,52)
    assert pos(n)and pos(sub(d,n))and(9,4)in E
    A=plus(times(d,X[4]),times(n,diff(X[9],X[4])))
    assert all(le(dot(diff(times(d,Y[0]),A),f),mul(cost,d))for f in F)
    # Every rod is strictly separated from X[2] by a test normal.
    assert all(any(all(pos(sub(dot(diff(X[2],Y[t]),f),cost)) for t in (i,j))for f in N)
            for i,j in E)
if __name__=='__main__':
    lower()
    c=run()
    c.evaluate(json.loads(Path(__file__).with_name('corners.json').read_text(encoding='ascii')))
    assert c.stats==Counter(far=7,hit=1,done=51,terms=239,tight=1)
    assert c.maxrank==Counter(unique=1)
    print('Corner-only upper and lower',dict(c.stats),dict(c.maxrank))
