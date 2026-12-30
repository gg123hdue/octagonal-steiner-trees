"""Sharp lower-level distance to the two exterior ordinary minimizers."""
from gap_table import *
def positions(j,x):
    d,h,t=table()[j-1]
    seq,P,M,E0,C=methods(d,h)
    y=tuple(x[k]for k in t)
    a=tuple(dot(z,y)for z in C)
    assert min(a)>=0 and sum(a)==dot(A[14],x)
    p=points(tuple(dot(k,a)for k in M))
    return tuple(sub(p[(k+6)%8],p[6])for k in range(8))
def check():
    x=gap12()
    X=x[:-1]+(x[-2],)
    Y=(z,)*6+(o,)
    D=R(-42162,47269,6601)
    u=R(-12412,8783,13202)
    assert D-2*u==R(-4250,5498,943)>0
    R0=dirs()[:15]+[mul(o/3,c)for c in dirs()[15:]]
    def co(hot):return tuple(c for y in hot[1:]for c in y)
    g0=proj(0,2,1)
    assert max(dot(g0,v)for v in R0)==2
    assert max(diam(v)for v in R0)==16+12*r
    for j,name in [(5,'A'),(6,'C')]:
        t=target(43)[name]
        p=positions(j,X);q=positions(j,Y)
        # The same support works on each pair for both generating rays.
        H1,H2=matrix(X,t),matrix(Y,t)
        for (w,k),b0,b1 in zip(PAIRS,H1,H2):
            assert any(dot(y,sub(p[w],p[k]))>=b0 and dot(y,sub(q[w],q[k]))>=b1 for y in H)
        a=center(matrix(X,t));b=center(matrix(Y,t))
        assert price(matrix(X,t))==dot(A[43],X)
        assert price(matrix(Y,t))==dot(A[43],Y)
        assert dot(sub(A[14],A[43]),X)==u
        assert dot(sub(A[14],A[43]),Y)==0
        best=[]
        for s in range(8):
            z0=sub(co([rotate(v,s)for v in p]),a)
            z1=sub(co([rotate(v,s)for v in q]),b)
            if s==4:
                assert z1==(z,)*14
                assert diam(z0)==dot(g0,z0)==D
                for k in (1,2):
                    assert diam(sub(z0,mul(u,dirs()[k])))==D-2*u
            else:
                A0=max((dot(proj(i,k,f),z0),i,k,f)
                       for i,k in PAIRS for f in range(8)if dot(proj(i,k,f),z1)>=0)
                assert A0[0]-(16+12*r)*u>D-2*u
                best.append(A0)
        assert [(i,k,f)for v,i,k,f in best]==[(0,4,6),(0,4,7),(0,4,7),(0,4,0),(3,7,7),(0,4,5),(0,4,6)]
        assert min(t for t,*_ in best)==R(702830,-456767,13202)
        print('row',j,'supports',[(i,k,f)for v,i,k,f in best], 'minimum',min(t for t,*_ in best))
    print('PASS. Exact affine distance law until the plane level.')
if __name__=='__main__':check()