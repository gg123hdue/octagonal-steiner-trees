"""Convert the exact ordered profile to 24 data modules checked by Lean."""
from check_profile import *
from emit_lean import row
def depth(t):
    return 1 if t[0]=='done' else 1+max(map(depth,t[2]))
def encode(r,t,dep=0):
    kind=t[0]
    if kind=='done':
        # Lean multiplies all four coordinate columns by the denominator.
        # The sign constraint on each radius retains its unit coefficient.
        W=[]
        for a,b,w in t[1]:
            d=r.d[0] if w[0]==0 else 1
            f=10000*d
            W.append(f'({f*a},{f*b})')
        L=','.join(row(r,w)for a,b,w in t[1])
        return f".leaf [{','.join(W)}] [{L}]"
    j=t[1]
    if kind=='far':
        what=f'.far {j}'
        groups=[[x]for x in range(8)]
    else:
        what=f'.hit {str(j>=10).lower()} {j%10}'
        groups=t[3]
    br='\n'+'  '*(dep+2)
    children=[f'({str(S).replace(" ","")},{encode(r,q,dep+1)})' for S,q in zip(groups,t[2])]
    return f'.fork ({what}) ['+br+(','+br).join(children)+']'
def write(path,gi,t):
    if gi=='102':
        from check_corners import run
        g,i=10,2
        c=run()
    else:
        g,i=map(int,gi)
        c=Profile(g,i)
    c.evaluate(t)
    s=f'''import OctDartsVerify

/-! Directional certificate, relative orientation {g}, site {i}. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One.Darts

def case{gi} : Plan :=
  {encode(c,t)}

theorem ok{gi} : verify {g} {i} {depth(t)} init case{gi} = true := by decide +kernel

end Oct.One.Darts
#print axioms Oct.One.Darts.ok{gi}
'''
    (path/f'OctDartsC{gi}.lean').write_text(s,encoding='utf8')

if __name__=='__main__':
    source=Path(__file__).with_name('profile.json')
    verify_profile()
    out=Path(sys.argv[1])
    out.mkdir(parents=True,exist_ok=True)
    data=json.loads(source.read_text(encoding="ascii"))
    data["102"]=json.loads(source.with_name('corners.json').read_text(encoding="ascii"))
    print('Depth',max(map(depth,data.values())))
    for gi,t in sorted(data.items()):
        write(out,gi,t)
