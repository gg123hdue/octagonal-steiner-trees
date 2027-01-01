"""Placement dimensions at first and second topology values on the family."""
from six_exact import *
from family_verify import cases,at,vec,verify_native,Q,defaultdict
from math import lcm
def base(t):
    v=vec(t)
    L=lcm(*(u.denominator for z in v for u in (z.a,z.b)))
    return ([(int(z.a*L),int(z.b*L))for z in v],L)
def check_rank(i,groups,cost):
    known={'X':'AB.ABC.EF','Y':'AC.ACE.BD CE.ACE.DF','J':'AB.ABC.DE BC.ABC.EF',
        'U':'CE.ACE.BD','Z':'BD.ABD.CE','V':'AB.ABC.DF AC.ABC.EF','W':'AB.ABD.CE BD.ABD.EF',
        'K':'AF.BD.CE','M':'AD.ABD.CE BD.ABD.CF AE.ACE.BD CE.ACE.BF'}
    table=[
       ('U0Z0K0','Y0W0M0'),('U1','Z3'),('U1','Z3Y0'),
       ('U1','Y0'),('U1Y0','W2'),('Y0','U1'),
       ('Y0','U1W0'),('Y1','U1W1'),('Y1','U0W1V1'),
       ('Y1','V1'),('Y1','V1X0'),('Y1','X0'),
       ('Y1X0','V1'),('X0','Y1'),('X0','Y1V1'),
       ('X0','V1'),('X0','V1J1'),('X0','V2J2'),('X0','V1J1')]
    for text,goal in zip(groups,table[i]):
        bits=[n+'/'+d for tag,d in zip(goal[::2],goal[1::2])for n in known[tag].split()]
        require(sorted(text.split())==sorted(bits),('rank claim',i))
    if i==4:require(31*cost[1]==Q(140,91),'tie at the second knot')
def study(db,callback):
    native={n:verify_native(n,db['.'.join(n)]) for n in trees()}
    out={}
    end=[Q(0)]+[x[0]for x in cases()]
    samples=[]
    for i,t in enumerate(end):
        samples.append(t)
        if t is not None:
            h=end[i+1]
            samples.append((t+h)/2 if h is not None else t+1)
    for i,t in enumerate(samples):
        vec0=base(t)
        groups=defaultdict(list)
        for n,parts in native.items():
            v=next(f for l,h,f in parts if h is None or (t is not None and t<=h))
            groups[at(v,t)].append(n)
        counts=[]
        for d in sorted(groups)[:2]:
            names=[]
            for n in groups[d]:
                id0=str(i)+'.'+'.'.join(n)
                z=callback(id0,n,vec0)
                (a,b,c),dimension=case(n,z,vec0)
                require(Q(a,b)==d*c,"cost for dimension")
                out[id0]=z
                names.append('.'.join(n)+'/'+str(dimension))
            counts.append(' '.join(names))
        check_rank(i,counts,sorted(groups)[:2])
        print('knot'if not i%2 else 'open',i,t,counts[0],'|',counts[1])
    return out
if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('family.json').read_text(encoding='ascii'))
    rows=json.loads(Path(__file__).with_name('family_rank.json').read_text(encoding='ascii'))
    require(study(data,lambda k,n,v:rows[k])==rows,'rank table')
    print('PASS')
