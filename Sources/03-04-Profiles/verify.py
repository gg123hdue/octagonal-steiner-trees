"""Check the distributed sources. Ignore extra files from compilations."""
from pathlib import Path
from hashlib import sha256
import sys

def verify():
    here=Path(__file__).resolve().parent
    found=set()
    for line in (here/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        code,name=line.split('  ',1)
        p=(here/name).resolve()
        if not p.is_relative_to(here) or name in found:raise ValueError(name)
        if sha256(p.read_bytes()).hexdigest()!=code:raise ValueError('mismatch '+name)
        found.add(name)
    if not found:raise ValueError('empty manifest')
    for p in here.rglob('*.py'):
        if p.relative_to(here).as_posix() not in found:raise ValueError('extra Python file '+p.name)
    print('PASS manifest',len(found),'source files and records')

def main():
    import argparse,subprocess,time
    if not __debug__ or sys.version_info<(3,11):raise SystemExit('Use Python 3.11+ with assertions.')
    here=Path(__file__).resolve().parent
    p=argparse.ArgumentParser(description='Check the two eight-terminal papers.')
    p.add_argument('--tables-only',action='store_true',help='omit the ordinary inventory and the geometric charts')
    args=p.parse_args()
    t=time.perf_counter()
    verify()
    def run(name,*arguments):
        folder=(here/name).parent
        print('==',name,*arguments,flush=True)
        subprocess.run([sys.executable,'-B','-E','-S','-s',Path(name).name,*arguments],
                       cwd=folder,check=True)
    run('split.py')
    run('source/check_upper.py')
    run('source/check_switch.py')
    run('source/check_marked.py')
    if not args.tables_only:
        run('support_check.py')
        run('deficit.py')
    run('envelope.py')
    run('price_tables.py')
    run('resources.py')
    run('shapes.py')
    run('choices.py')
    run('independent.py','.','paper')
    run('examples.py')
    print('PASS',('tables only' if args.tables_only else 'full finite checks'),
          'elapsed %.1f s'%(time.perf_counter()-t))
if __name__=='__main__':main()
