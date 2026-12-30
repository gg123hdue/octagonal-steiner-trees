"""Run one-core equilibrium and rank enumeration at orders 3 through 8.
No solver.  With --rebuild only, generate the sparse averages afresh.
"""
from weak_cases import *
from frames import generate
import tempfile,subprocess,os
CASES={
    # frame count, no admissible root, t outside I, negative charge, good,
    # number of suffix rows, elementary comparisons, pending rows
    3:(2,0,0,0,2,2,2,0),4:(30,0,8,0,22,22,22,0),
    5:(187,0,73,38,76,81,79,2),6:(4124,26,1729,1347,1022,1569,1520,49),
    7:(50512,891,21158,20894,7569,16187,15887,300),
    8:(1206595,53067,517540,535993,99995,299183,295431,3752)}
def pools(n):
    if n==8:return data()[3]
    return [suffix(decode(ln[1:]))for ln in (ROOT/'prices.low').read_text(encoding='ascii').splitlines() if int(ln[0])==n]
def read_cases(path):
    special={}
    with path.open(encoding='ascii')as f:
        for line in f:
            w,s,h,rest=line.split(maxsplit=3)
            key=w,s,h
            if key in BAD or key==STAR:
                fields=list(map(int,rest.split()))
                assert len(fields)==56 and key not in special
                t=R(*fields[1:4])
                edge={divmod(fields[j],10):R(*fields[j+1:j+4])for j in range(4,56,4)}
                special[key]=t,edge
    return special
def pending(n,matches,residual,needed):
    D=set()
    count=0
    for line in residual.read_text(encoding='ascii').splitlines():
        count+=1
        w,s,h,*fields=line.split()
        if (w,s,h) in BAD:continue
        assert (w,s,h)!=STAR and len(fields)==3*(n-1)
        p=list(map(int,fields))
        D.add(tuple(R(*p[i:i+3])for i in range(0,len(p),3)))
    assert count==needed
    rows=sorted(pareto(sorted(D)))
    print('Distinct pending suffixes',len(D),'joint antichain',len(rows),flush=True)
    if n==8:rows+=exceptional(read_cases(matches))
    return rows
def verify_mix(B,p,M):
    Y=(z,)*len(p);total=z
    for i,w in M:
        assert type(i)is int and 0<=i<len(B)
        a,=witness([w]);assert a>0
        total+=a;Y=add(Y,mul(a,B[i]))
    assert total==1 and bigger(p,Y)
def generate_mix(B,p):
    from make_profiles import solve_convex
    ok,comb=solve_convex(B,p)
    assert ok,(p,comb)
    return [[i,encode(v)]for i,v in comb]
def replay(working,build):
    tmp=Path(working)
    exe={}
    for stem in ('inventory','catalog'):
        exe[stem]=tmp/(stem+('.exe'if os.name=='nt'else ''))
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-ftrapv',
            '-fsanitize=undefined','-fsanitize-undefined-trap-on-error',str(ROOT/(stem+'.cpp')),
            '-o',str(exe[stem])],check=True)
    archive=ROOT/'support.json'
    C={}if build else json.loads(archive.read_text(encoding='ascii'))
    for n,expected in CASES.items():
        F,S,P,U=[tmp/f'{tag}{n}.dat'for tag in ('graph','stress','pool','residual')]
        with F.open('w',encoding='ascii',newline='\n')as f:generate(n,f)
        B=pools(n)
        with P.open('w',encoding='ascii',newline='\n')as f:
            print(len(B),file=f)
            for v in B:f.write(' '.join(f'{t.a} {t.b} {t.d}'for t in v)+'\n')
        def cmd(tag,*args):
            out=subprocess.run([str(exe[tag]),*map(str,args),str(n)],text=True,check=True,capture_output=True)
            print(out.stderr.strip(),flush=True)
            return out.stderr.splitlines()
        u=cmd('inventory',F,S)
        v=cmd('catalog',S,P,U)
        key,a,b,c,d,e,g,i=u[0].split()
        assert key=='ALL'and c=='0'and i=='0'
        key,w,_,l,_,h,_,j,_=v[-1].split()
        assert key=='DONE'and int(w)==int(g)-int(n==8)
        assert tuple(map(int,(a,b,d,e,g,l,h,j)))==expected
        rows=pending(n,S,U,int(j))
        if build:C[str(n)]=[generate_mix(B,p)for p in rows]
        for p,mix in zip(rows,C[str(n)],strict=True):verify_mix(B,p,mix)
    if build:archive.write_text(json.dumps(C,separators=(',',':'))+'\n',encoding='ascii',newline='\n')
    print('PASS. All small orders and all ordinary eight-terminal tests.',flush=True)
if __name__=='__main__':
    assert sys.argv[1:]in ([],['--rebuild'])
    with tempfile.TemporaryDirectory(dir=ROOT)as working:
        replay(working,len(sys.argv)>1)
