"""Build Lean proofs in a fresh directory. Python 3.10+, standard library."""
import argparse, hashlib, json, os, re, shutil, sys, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
from time import monotonic
if sys.platform=='win32':
    for h in (sys.stdout,sys.stderr):
        if hasattr(h,'reconfigure'):
            h.reconfigure(encoding='utf-8',errors='backslashreplace')
here=Path(__file__).resolve().parent
expected='4.37.1'
def audit():
    names=set()
    for line in (here/'SHA256SUMS').read_text(encoding='ascii').splitlines():
        want,s=line.split('  ',1)
        if s in names or not (here/s).resolve().is_relative_to(here):
            raise ValueError(s)
        names.add(s)
        if hashlib.sha256((here/s).read_bytes()).hexdigest()!=want:
            raise ValueError('Checksum mismatch '+s)
    spec=json.loads((here/'proofs.json').read_text(encoding='utf8'))
    sources={n:(here/'Proofs'/(n+'.lean')) for n in spec['groups']}
    if set('Proofs/'+n+'.lean' for n in sources)!=set(t for t in names if t.endswith('.lean')):
        raise ValueError('Module listing mismatch')
    graph={}
    for n,path in sources.items():
        text=path.read_text(encoding='utf8')
        mods=[]
        for line in re.findall(r"^(?:public )?import +([^\n]+)",text,re.M):
            mods.extend(line.split('--')[0].split())
        graph[n]={k for k in mods if k in sources}
    todo=['Aggregate']; found=set()
    while todo:
        n=todo.pop()
        if n not in found:
            found.add(n)
            todo.extend(graph[n])
    if found!=set(graph): raise ValueError('Unreachable modules '+repr(set(graph)-found))
    print('Verified',len(names),'files including',len(graph),'reachable modules',flush=True)
    return spec,sources,graph
def settings(args,tmp):
    env=os.environ.copy()
    root=args.mathlib.resolve()
    pkgs=root/'.lake/packages'
    if not root.is_dir(): raise ValueError('Missing prebuilt mathlib directory')
    if (root/'lean-toolchain').read_text().strip()!='leanprover/lean4:v'+expected:
        raise ValueError('Different mathlib toolchain')
    if args.mathlib==here/'.lake/packages/mathlib': pkgs=root.parent
    elif args.packages: pkgs=args.packages.resolve()
    libraries=[d/'.lake/build/lib/lean' for d in [root]+sorted(pkgs.iterdir()) if d.is_dir()]
    if not (libraries[0]/'Mathlib/Analysis/Convex/Combination.olean').is_file():
        raise RuntimeError('Prepare the mathlib cache first')
    env['LEAN_PATH']=os.pathsep.join(map(str,[tmp]+[p for p in libraries if p.is_dir()]))
    env['PATH']=os.pathsep.join([str(Path(shutil.which(args.lean) or args.lean).resolve().parent)]+
         [str(p.parent.parent/'bin')for p in libraries]+[env['PATH']])
    ver=subprocess.check_output([args.lean,'--version'],cwd=tmp,env=env).decode('utf-8','replace')
    if not re.search(r'version '+re.escape(expected)+r'\b',ver):
        raise RuntimeError(ver)
    print(ver.strip(),flush=True)
    return env

def replay(args,tmp,spec,sources,graph):
    start=monotonic()
    shutil.copyfile(here/'lean-toolchain',tmp/'lean-toolchain')
    for n,p in sources.items():shutil.copyfile(p,tmp/p.name)
    env=settings(args,tmp)
    def run(n):
        cmd=[args.lean,'-j','1','-s','65536','-o',n+'.olean',n+'.lean']
        proc=subprocess.run(cmd,cwd=tmp,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        t=proc.stdout.decode('utf-8','replace')
        if proc.returncode or re.search(r"declaration uses .?sorry|sorryAx|admit\b",t):
            print(t[:2400],flush=True)
            raise RuntimeError(n+' failed')
        if t.strip() and n!='Aggregate':
            print(n+' diagnostics '+t.strip()[:360],flush=True)
        return t
    built=set()
    pending=set(graph)
    running={}
    entry=''
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            ready=sorted((m for m in pending if graph[m]<=built),
                key=lambda m:(spec['groups'][m]=='base',-sources[m].stat().st_size,m))
            for m in ready[:args.jobs-len(running)]:
                pending.remove(m)
                running[pool.submit(run,m)]=m
            if not running:raise ValueError('Cycle '+str(sorted(pending)[:5]))
            for future in wait(running,return_when=FIRST_COMPLETED)[0]:
                ans=future.result()
                n=running.pop(future)
                if n=='Aggregate':entry=ans
                built.add(n)
                if len(built)%20==0 or len(built)==len(graph):
                    print(f'{len(built)}/{len(graph)} built in {monotonic()-start:.1f}s',flush=True)
    print(entry,flush=True)
    allowed={'propext','Quot.sound','Classical.choice'}
    for target in spec['targets']:
        m=re.search(r"'"+re.escape(target)+r"' depends on axioms:\s*\[([^\]]*)\]",entry)
        if not m or not {s.strip() for s in m.group(1).split(',')}<=allowed:
            raise ValueError('Check axioms of '+target)
    print('PASS',len(spec['targets']),'axiom lists',flush=True)
    if args.external: independent(args,tmp,env,spec)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--hash-only',action='store_true')
    p.add_argument('--external',action='store_true')
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--mathlib',type=Path,default=here/'.lake/packages/mathlib')
    p.add_argument('--packages',type=Path)
    p.add_argument('--lean',default=os.environ.get('LEAN_CLI','lean'))
    p.add_argument('--out',type=Path,help='keep a new build folder')
    args=p.parse_args()
    if args.jobs<1:p.error('jobs must be positive')
    data=audit()
    if args.hash_only:return
    if args.out:
        tmp=args.out.resolve()
        tmp.mkdir(parents=True,exist_ok=False)
        replay(args,tmp,*data)
    else:
        with tempfile.TemporaryDirectory(dir=here)as td:replay(args,Path(td),*data)

def independent(args,tmp,env,spec):
    prefix=Path(subprocess.check_output([args.lean,'--print-prefix'],cwd=tmp,env=env).decode().strip())
    def tool(name):
        exe=shutil.which(name,path=str(prefix/'bin')) or shutil.which(name,path=env['PATH'])
        if exe is None: raise FileNotFoundError('Missing executable '+name)
        return exe
    t=spec['targets']
    src=tmp/'export.ndjson'
    pp=tmp/'checked_statements.txt'
    pp.write_bytes(b'')
    with src.open('wb') as stream:
        subprocess.run([tool('leanexport'),'Aggregate','--',*t],stdout=stream,cwd=tmp,env=env,check=True)
    print('Exported',src.stat().st_size,'bytes',flush=True)
    print('Export SHA256',hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)
    cfg=dict(export_file_path=str(src), pp_output_path=str(pp), pp_declars=t,
             num_threads=min(args.jobs,3),nat_extension=True,string_extension=True,
             stack_size_bytes=67108864,print_success_message=True,
             permitted_axioms=['propext','Classical.choice','Quot.sound'],
             unpermitted_axiom_hard_error=True)
    (tmp/'check.json').write_text(json.dumps(cfg),encoding='utf8')
    r=subprocess.run([tool('nanoda_bin'),'check.json'],cwd=tmp,env=env,check=True,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(r.stdout.decode('utf8','replace'),flush=True)
    if not re.search(rb'Checked [0-9]+ declarations with no errors',r.stdout):
        raise ValueError('Check external diagnostics')
    result=pp.read_text(encoding='utf8')
    missing=[name for name in t if not re.search(r'\btheorem '+re.escape(name)+r'\b',result)]
    if missing: raise ValueError('Missing statements '+str(missing))
    print('PASS external checker',len(t),'theorems',flush=True)
if __name__=='__main__':main()
