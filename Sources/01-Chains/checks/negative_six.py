"""Run invalid in-memory controls. The distributed certificates are read-only."""
from copy import deepcopy
from six_exact import *
from family_verify import verify_native
def reject(tag,fn):
    try:fn()
    except ValueError as e:
        print('rejected',tag,'-',e)
        return
    raise AssertionError(tag+' was accepted')
def check():
    path=Path(__file__).resolve().parent
    js=json.loads((path/'six_witness.json').read_text())
    n=('AB','ABC','EF')
    z=js['ideal']['.'.join(n)]
    def test(f):return case(n,f,'ideal')
    test(z)
    d=deepcopy(z);d[1][0][1]+=1
    reject('bad amplitude',lambda:test(d))
    d=deepcopy(z);d[1][0][0]=(d[1][0][0]+1)%8
    reject('wrong direction',lambda:test(d))
    d=deepcopy(z);d[3][0][0]+=150*d[2]
    reject('infeasible dual',lambda:test(d))
    reject('wrong coordinates',lambda:case(n,z,'six'))
    tab=json.loads((path/'family.json').read_text())
    k=next(k for k,parts in tab.items()if len(parts)>1)
    a=tuple(k.split('.'));parts=tab[k]
    verify_native(a,parts)
    reject('missing tail',lambda:verify_native(a,parts[:-1]))
    s=deepcopy(parts);s[0][0]=[0,0,1]
    reject('bad interval order',lambda:verify_native(a,s))
    s=deepcopy(parts);s[0][0][0]+=1
    reject('shifted breakpoint',lambda:verify_native(a,s))
    s=deepcopy(parts);s[0][2][1][0][1]+=1
    reject('wrong endpoint',lambda:verify_native(a,s))
    print('PASS: eight negative controls')
if __name__=='__main__':check()