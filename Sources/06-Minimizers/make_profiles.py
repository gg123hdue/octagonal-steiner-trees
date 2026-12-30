"""Rebuild the convex witnesses from scratch using exact primal simplex.
Run in a private copy if you want to overwrite profiles.json.
No continuous input tables or optimization packages are required.
"""
from profiles import *

def solve_convex(cols, q):
    # Maximize sum t_i with columns * t <= q, t >= 0.
    # The current basic inverse is updated by row operations.
    d=len(q);m=len(cols)
    eye=[tuple(o if i==j else z for j in range(d))for i in range(d)]
    X=cols+eye;profit=[o]*m+[z]*d;B=list(range(m,m+d))
    A=eye.copy()
    for step in range(5000):
        # Bland's rule, with early exit at primal objective >= 1.
        x=[dot(row,q)for row in A]
        assert min(x)>=0
        value=sum(y for j,y in zip(B,x) if j<m)
        if value>=1:
            return True,[(j,y/value)for j,y in zip(B,x)if j<m and y>0]
        pi=tuple(sum((a for j,a in zip(B,col) if j<m),z)for col in zip(*A))
        enter=next((j for j,t in enumerate(X)if j not in B and profit[j]>dot(t,pi)),None)
        if enter is None:
            assert min(pi)>=0 and all(dot(y,pi)>=1 for y in cols)
            assert dot(q,pi)<1
            return False,pi
        col=[dot(row,X[enter])for row in A]
        i=min((x[j]/v,B[j],j)for j,v in enumerate(col)if v>0)[-1]
        B[i]=enter
        A[i]=mul(1/col[i],A[i])
        for k in range(d):
            if k!=i:A[k]=sub(A[k],mul(col[k],A[i]))
    raise AssertionError('Unexpected pivot count')

def reduce_rows(pool):
    uniq=[];bad=[]
    for j,q in enumerate(pool):
        if len(pool)==1:
            uniq.append([j,[encode(o)for x in q]])
            continue
        ok,data=solve_convex(pool[:j]+pool[j+1:],q)
        if not ok:uniq.append([j,list(map(encode,data))])
        else:bad.append(j)
    indices=[i for i,_ in uniq]
    cols=[pool[i]for i in indices]
    mix=[]
    for j in bad:
        ok,sol=solve_convex(cols,pool[j])
        assert ok
        mix.append([j,[[indices[k],encode(x)]for k,x in sol]])
    return dict(unique=uniq,convex=mix)

def main():
    G,A=profiles()
    old={};cert={}
    for m in range(2,9):
        entries,J=candidates(m,old,A)
        one=reduce_rows(entries)
        print('order',m,'pool',len(entries),'kept',len(one['unique']),'dominated',len(one['convex']),flush=True)
        old[m]=verify(entries,one)
        cert[str(m)]=one
    s=json.dumps(cert,separators=(',',':'))+'\n'
    (ROOT/'profiles.json').write_text(s,encoding='ascii',newline='\n')
if __name__=='__main__':main()
