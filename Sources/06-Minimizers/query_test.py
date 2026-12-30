"""Independent exact spot checks of the consolidated command and printed data."""
from plane_query import *
def run_tests():
    source=(ROOT/'pm-gap.tex').read_text(encoding='utf8')
    for index,line in enumerate((ROOT/'gap-table.dat').read_text(encoding='ascii').splitlines(),1):
        row=str(index)+'&'+'&'.join(r'\texttt{'+u+'}'for u in line.split())+r'\\'
        assert row in source
    assert index==21
    for name,m in zip(('peak23','peak8','gap12','gap7'),(23,8,12,7)):
        x=args_x([name])
        l,q0,t,T=cases(x)
        a,b,c,K=us.unsplit(x)
        assert (a,b,c,len(K))==(l,q0,t,m)and not T
        print(name,m)
    for name,expected in zip(SAMPLES,('36','334','45','334')):
        x=args_x([name]);_,q0,_,T=cases(x)
        assert expected in T and len(T)==(3 if expected=='334'else 1)
        for u0,v0 in product((o/2,3*o/4,o),repeat=2):validate(x,q0,witness(x,T,u0,v0))
        print(name,'active types',sorted(T))
    _,q0,_,T=cases(DEFORM)
    P=None
    for j in range(11):
        h=j*o/20
        p,E=deformation(h)
        validate(DEFORM,q0,(p,E))
        if P is None:P=p
        assert P==p
        assert sum(max(0,sum(v in e for e in E)-1)for v in p)==1+int(h==0)
    print('Fixed terminals and changing cut type verified.')
    count=Counter()
    for a in combinations_with_replacement(range(1,6),7):
        x=tuple(map(R,a));l,q0,t,T=cases(x)
        if q0<t:count['unsplit']+=1;continue
        for w in (o/2,o):validate(x,q0,witness(x,T,w,w))
        count[tuple(sorted(T))]+=1
    print('Small integer lists',count)
    assert sum(count.values())==330
    print('PASS consolidated query examples.')
if __name__=='__main__':
    from itertools import combinations_with_replacement
    run_tests()
