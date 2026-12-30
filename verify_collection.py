"""Offline integrity check and reproduction driver for this collection."""
import argparse,hashlib,os,sys,subprocess,tempfile,zipfile
from pathlib import Path,PurePosixPath
ROOT=Path(__file__).resolve().parent
JOBS={
 '01-Chains':('validate_files.py','checks/reproduce.py','checks/table_order.py','checks/reflection.py'),
 '02-Ratio':('verify.py','proof.py','check.py','circle.py','network_check.py'),
 '03-04-Profiles':('verify.py',),
 '05-Counts':('integrity.py','check.py'),
 '06-Minimizers':('verify.py','distance_twins.py','ordinary_examples.py','gap_table.py','gap_jump.py','query_test.py','split.py','ordinary.py','gap.py')}
BRIEF={'03-04-Profiles':('verify.py --tables-only',),'05-Counts':('integrity.py','arrays.py'),'06-Minimizers':JOBS['06-Minimizers'][:-2]}
FORMAL={'Lean-Four-Six':('run.py',),'Lean-Unit-Diagrams':('verify.py','circle.py','drive.py'),'Lean-Eight-Integral':('run.py','thresholds.py')}
def verify(data):
    seen=set()
    for entry in data['SHA256SUMS'].decode('utf-8-sig').splitlines():
        code,k=entry.split('  ',1)
        if k in seen or k=='SHA256SUMS' or hashlib.sha256(data[k]).hexdigest()!=code:
            raise ValueError('Digest mismatch or duplicate entry '+k)
        seen.add(k)
    if not seen or set(data)-seen!={'SHA256SUMS'}:raise ValueError('Invalid inventory')
    return len(seen)
def unpack(z,folder=None):
    with zipfile.ZipFile(z)as f:
        names=f.namelist()
        data={}
        case=set()
        for k in names:
            n=PurePosixPath(k)
            if (n.is_absolute()or'..' in n.parts or n.as_posix()!=k or
                ':'in k or '\\'in k or k.lower()in case or not n.parts):
                raise ValueError('Invalid path '+k)
            case.add(k.lower())
            data[k]=f.read(k)
        count=verify(data)
        if folder is not None:
            for k,b in data.items():
                dst=folder/k
                dst.parent.mkdir(parents=True,exist_ok=True)
                dst.write_bytes(b)
        return count
def replay(z,cmds,jobs=2):
    print('Verifying',z.name,flush=True)
    with tempfile.TemporaryDirectory(prefix='oct-')as d:
        wd=Path(d)
        unpack(z,wd)
        for cmd in cmds:
            args=[sys.executable,'-B','-E','-S','-s','-X','utf8',*cmd.split()]
            if cmd in ('drive.py','run.py'):args.extend(['--jobs',str(jobs)])
            if cmd=='run.py' and os.environ.get('LEAN_CLI'):args.extend(['--lean',os.environ['LEAN_CLI']])
            print('Running',cmd,flush=True)
            subprocess.run(args,cwd=wd,check=True)
        print('PASS',z.name,flush=True)
def main():
    if sys.version_info<(3,11)or not __debug__:raise SystemExit('Use Python 3.11+ with assertions.')
    p=argparse.ArgumentParser(description=__doc__)
    x=p.add_mutually_exclusive_group()
    x.add_argument('--full',action='store_true',help='execute finite checks including the C++ enumerations')
    x.add_argument('--quick',action='store_true',help='execute selected standard-library checks')
    p.add_argument('--lean',action='store_true',help='build the three Lean supplements')
    p.add_argument('--jobs',type=int,default=2,help='parallel Lean workers')
    p.add_argument('--only',choices=('01','02','03','04','05','06'),help='limit execution to a paper, grouping 03 with 04')
    a=p.parse_args()
    if a.jobs<1:p.error('Use a positive worker count')
    rootdata={'SHA256SUMS':(ROOT/'SHA256SUMS').read_bytes()}
    for row in rootdata['SHA256SUMS'].decode().splitlines():
        _,k=row.split('  ',1)
        f=(ROOT/k).resolve()
        if not f.is_relative_to(ROOT):raise ValueError(k)
        rootdata[k]=f.read_bytes()
    print('PASS outer manifest',verify(rootdata))
    paths=[]
    for sub,T in [('Sources',JOBS),('Lean',FORMAL)]:
        for n in T:
            r=sub+'/'+n+'.zip'
            if r not in rootdata:raise ValueError(r)
            print('PASS nested manifest',r,unpack(ROOT/r))
    key='03'if a.only=='04'else a.only
    if a.full or a.quick:
        for n,c in JOBS.items():
            if key and not n.startswith(key):continue
            replay(ROOT/'Sources'/(n+'.zip'),BRIEF.get(n,c)if a.quick else c)
    if a.lean:
        for k,(n,c) in zip(('01','02','03'),FORMAL.items()):
            if key and key!=k:continue
            replay(ROOT/'Lean'/(n+'.zip'),c,a.jobs)
    print('PASS all requested checks.')
if __name__=='__main__':main()
