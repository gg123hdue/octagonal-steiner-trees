"""Emit Lean proof data. The JSON-to-syntax translation is outside the trust base."""
from check_one import *
def row(r,word):
    k,*z=word
    if k==0:return f'.rad {str(bool(z[0])).lower()}'
    if k==2:return f'.tip {z[0]} {z[1]}'
    if k==1:side,n,j,t=z
    if k==3:
        a,l,n=z
        side,j=divmod(a,10)
        h=N[n]
        T=r.X if side else r.Y
        t,v=E[l]
        if pos(dot(diff(T[v],T[t]),h)):t=v
    return f'.arm {str(bool(side)).lower()} {j} {n} {t}'
def encode(r,t,dep=0):
    kind=t[0]
    if kind=='done':
        W=','.join('(%s,%s)'%(a,b)for a,b,_ in t[1])
        L=','.join(row(r,w)for a,b,w in t[1])
        return f'.leaf [{W}] [{L}]'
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
    g,i=map(int,gi)
    c=Check(g,i)
    c.evaluate(t)
    s=f'''import OctSoloVerify

/-! Exact one-block certificate, relative orientation {g}, site {i}. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 40000
namespace Oct.One

def case{gi} : Plan :=
  {encode(c,t)}

theorem ok{gi} : verify {g} {i} 6 init case{gi} = true := by decide +kernel

end Oct.One
#print axioms Oct.One.ok{gi}
'''
    (path/f'OctSoloC{gi}.lean').write_text(s,encoding='utf8')
if __name__=='__main__':
    source=Path(__file__).with_name('one-block.json')
    verify(source)
    out=Path(sys.argv[1])
    out.mkdir(parents=True,exist_ok=True)
    data=json.loads(source.read_text(encoding="ascii"))
    extra=json.loads(source.with_name("parallel.json").read_text(encoding="ascii"))
    assert set(extra)=={"00","01","02"}
    for key,t in sorted({**data,**extra}.items()):
        write(out,key,t)
    print("Wrote 24 Lean certificates")
