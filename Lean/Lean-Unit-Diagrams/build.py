"""Isolated source builds for the finite closure."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import subprocess,os,sys,time,argparse
base=Path(__file__).resolve().parent
def build(name):
    env=os.environ.copy()
    env['LEAN_PATH']=str(base)
    path=base/(name+'.lean')
    t0=time.monotonic()
    args=['-j','1','-s','65536','-o',name+'.olean',name+'.lean']
    p=subprocess.run([os.environ.get('LEAN_CLI','lean'),*args],cwd=base,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (base/(name+'.txt')).write_bytes(p.stdout)
    text=p.stdout.decode('utf8',errors='replace')
    print(name,p.returncode,round(time.monotonic()-t0,2),text[:370] if p.returncode else text.strip()[-100:],flush=True)
    if p.returncode:raise RuntimeError(name)
    return name
def group(names,jobs):
    with ThreadPoolExecutor(jobs) as x:
        tasks=[x.submit(build,i)for i in names]
        try:
            for r in as_completed(tasks):r.result()
        except:
            for q in tasks:q.cancel()
            raise
if __name__=='__main__':
    group(sys.argv[2:],int(sys.argv[1]))
