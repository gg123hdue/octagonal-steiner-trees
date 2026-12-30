"""Audit the sharp eight-site algebraic inequality with Lean 4.37.1."""
from pathlib import Path
import sys, os, subprocess, argparse, time, tempfile, hashlib
from concurrent.futures import ThreadPoolExecutor, as_completed
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--lean',default='lean',help='Lean 4.37.1 executable')
p.add_argument('--jobs',default=2,type=int,help='concurrent cells')
args=p.parse_args()
root=Path(__file__).resolve().parent
os.chdir(root)
start=time.monotonic()
names='Core Arith Seven Rows8 Cell40 Cell41 Cell43 Recover8 Barrier PeakUpper AtPeak Sharp Gap Example9 Example36 Example134 Round Combine Inequality Failure Deriv9 Deriv36 Deriv134 Threshold Scale Minimal'.split()
def check_inputs():
    if (root/'SHA256SUMS').exists():
        for s in (root/'SHA256SUMS').read_text(encoding='ascii').splitlines():
            digest,n=s.split('  ',1)
            if hashlib.sha256((root/n).read_bytes()).hexdigest()!=digest:raise ValueError(n)
    for m in names:
        data=(root/(m+'.lean')).read_text(encoding='utf-8')
        for token in ('sorry','axiom ','native_decide','unsafe ','admit','implemented_by'):
            if token in data:raise RuntimeError(m+' has a token requiring review: '+token)
def compile_one(module):
    obj=dest/(module+'.olean')
    proc=subprocess.run([args.lean,'-j','1','-o',str(obj),module+'.lean'],env=env,capture_output=True)
    out=proc.stdout+proc.stderr
    if out:print(out.decode('utf-8','replace'),flush=True)
    if proc.returncode!=0 or not obj.is_file():raise RuntimeError(module)
    if b'sorry' in out or b'native_decide' in out:raise RuntimeError(module)
    required=(root/(module+'.lean')).read_text(encoding='utf-8').count('#print axioms ')
    if out.count(b'[propext, Classical.choice, Quot.sound]')!=required:raise RuntimeError('unexpected dependency list '+module)
    print('checked',module,round(time.monotonic()-start,2),flush=True)

check_inputs()
v=subprocess.check_output([args.lean,'--version']).decode()
print(v.rstrip(),flush=True)
if '4.37.1' not in v:raise RuntimeError('use Lean 4.37.1')
with tempfile.TemporaryDirectory(prefix='olean-',dir=root)as tmp:
    dest=Path(tmp)
    env=dict(os.environ,LEAN_PATH=str(dest))
    subprocess.run([sys.executable,'-B','-S','link_rows.py'],check=True)
    for m in names[:4]:compile_one(m)
    with ThreadPoolExecutor(max_workers=args.jobs)as pool:
        for t in as_completed([pool.submit(compile_one,n)for n in names[4:7]]):t.result()
    for m in names[7:13]:compile_one(m)
    with ThreadPoolExecutor(max_workers=args.jobs)as pool:
        for t in as_completed([pool.submit(compile_one,n)for n in names[13:16]]):t.result()
    for m in names[16:19]:compile_one(m)
    with ThreadPoolExecutor(max_workers=args.jobs)as pool:
        for t in as_completed([pool.submit(compile_one,n)for n in names[19:23]]):t.result()
    for m in names[23:]:compile_one(m)
print('PASS',len(names),'source modules')
