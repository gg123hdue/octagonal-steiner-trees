"""Optional witness regeneration by exact simplex. Operate on a private copy."""
from chord import *
def solve_mix(C,a,b):
    cols=[q+(z,)for q in C]+[sub(a,b)+(o,)]
    q=a+(o,)
    # Maximize sum t_i with columns * t <= q, t >= 0.
    # The current basic inverse is updated by row operations.
    d=len(q);m=len(cols)
    eye=[tuple(o if i==j else z for j in range(d))for i in range(d)]
    X=cols+eye;profit=[o]*(m-1)+[z]*(d+1);B=list(range(m,m+d))
    A=eye.copy()
    for step in range(5000):
        # Bland's rule, with early exit at primal objective >= 1.
        x=[dot(row,q)for row in A]
        assert min(x)>=0
        value=sum(y for j,y in zip(B,x) if j<m-1)
        if value>=1:
            return True,([(j,y/value)for j,y in zip(B,x)if j<m-1 and y>0],sum((y for j,y in zip(B,x)if j==m-1),z))
        pi=tuple(sum((a for j,a in zip(B,col) if j<m-1),z)for col in zip(*A))
        enter=next((j for j,t in enumerate(X)if j not in B and profit[j]>dot(t,pi)),None)
        if enter is None:
            assert min(pi)>=0 and all(dot(y,pi)>=1 for y in cols[:-1])and dot(cols[-1],pi)>=0
            assert dot(q,pi)<1
            return False,pi
        col=[dot(row,X[enter])for row in A]
        i=min((x[j]/v,B[j],j)for j,v in enumerate(col)if v>0)[-1]
        B[i]=enter
        A[i]=mul(1/col[i],A[i])
        for k in range(d):
            if k!=i:A[k]=sub(A[k],mul(col[k],A[i]))
    raise AssertionError('Unexpected pivot count')


if __name__=='__main__':
    B,todo=tasks()
    cert=[]
    for a,b in todo:
        ok,mix=solve_mix(B,a,b)
        assert ok
        M,t=mix
        cert.append([[[j,encode(v)]for j,v in M],encode(t)])
    check(B,todo,cert)
    (ROOT/'chord.json').write_text(json.dumps(cert,separators=(',',':'))+'\n',encoding='ascii',newline='\n')
