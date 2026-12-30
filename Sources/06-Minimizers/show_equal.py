"""Display every exact equality set in the region Q < M_lin.
Pass seven nondecreasing positive rationals or a:b:d for (a+b*sqrt(2))/d.
Without arguments this prints the four-set example.
"""
import sys
from fractions import Fraction
from plane_equal import allsolutions,points,lengths,SAMPLES,R,qval,norm,sub,PAIRS

def parse(a):
    if ':' in a:
        n,b,d=map(int,a.split(':'))
        if not d:raise ValueError('zero denominator')
        return R(n,b,d)
    v=Fraction(a)
    return R(v.numerator,0,v.denominator)

def run(args):
    if args in (['-h'],['--help']):
        print(__doc__)
        return
    if not args or args==['example']:
        x=SAMPLES[3]
    else:
        try:
            x=tuple(map(parse,args))
        except (ValueError,ZeroDivisionError):
            raise SystemExit(__doc__)from None
    if len(x)!=7 or x[0]<=0 or any(a>b for a,b in zip(x,x[1:])):
        raise SystemExit(__doc__)
    print('r = sqrt(2)')
    print('x =',x)
    _,K,Q=qval(x)
    print('Q =',Q,'    M_lin =',K)
    if Q>=K:
        raise SystemExit('The classification in this note is restricted to Q < M_lin.')
    i,L,Q,K,sols=allsolutions(x)
    print('i =',i,'   L =',L,'   distinct minimizing sets =',len(sols))
    for p,n in sols.items():
        print('\nRepresentative',n)
        P=points(p)
        for k,v in enumerate(P):
            print('  p'+str(k),'=',v)
        print('  arms =',lengths(p))
        B=[[norm(sub(v,w))for v in P]for w in P]
        M=[row[:]for row in B]
        for k in range(8):
            for a in range(8):
                for b in range(8):
                    M[a][b]=min(M[a][b],max(M[a][k],M[k][b]))
        print('  contacts =',' '.join(str(a)+str(b)for a,b in PAIRS if B[a][b]==M[a][b]))

if __name__=='__main__':run(sys.argv[1:])
