"""Check the symmetry identities used in the endpoint and three-site recurrence."""
from strips import R,u,q,vector,frames,plus,mul,generators
if not __debug__:raise RuntimeError("Use a Python interpreter with assertions")
def J(v):return v[::-1]
def sub(a,b):return plus(a,mul(-1,b))
def kappa(u0):return int(u0[0]+u0[1]>0 or (u0[0]+u0[1]==0 and u0[0]>0))
def main():
    b,c=generators(q/2)
    assert c==(-u,u) and J(c)==mul(-1,c) and J(b)==sub(b,c)
    # Affine in the index. The first two values determine each row map.
    for j in [0,1]:
        assert J(mul(j,c))==mul(-j,c)
        assert J(plus(b,mul(j,c)))==plus(b,mul(-j-1,c))
    D={(1,q),(q,1),(-q,1),(-1,q)}
    D|={mul(-1,v)for v in D}
    assert {J(v)for v in D}==D
    # Directions are affine in lambda. At the endpoint the normal is proportional
    # to (1,1). A projection zero is assigned NW left or SE right.
    masks=set(frames())
    for p in range(4):
        for j in range(6):
            a=vector(p,j,0)
            z=vector(p,j,1)
            assert sum(a)*sum(z)>=0
            for lam in (R(),R(1)):
                d=vector(p,j,lam)
                assert J(d)==vector(3-p,(5-j)%6,1-lam)
                if sum(d)==0:
                    assert d in ((-u,u),(u,-u))
                    assert kappa(J(d))==1-kappa(d)
                else:
                    assert kappa(J(d))==kappa(d)
        for lam in (R(),R(1)/2,R(1)):
            mask=tuple(kappa(vector(p,j,lam))for j in range(6))
            assert (p,mask)in masks
    print('Endpoint row maps, dual symmetry, four frames and all side labels verified.')
    # X_{i+3}=X_{i+1}+X_{i+2}-X_i in a free affine basis.
    A=(1,0,0);B=(0,1,0);C=(0,0,1)
    D=plus(B,C,mul(-1,A))
    assert plus(D,mul(-1,B))==plus(C,mul(-1,A))
    print('Four-site recurrence preserves the two-step difference.')
if __name__=='__main__':main()
