"""Build with an empty private module path. Never trust cached object files."""
import re, subprocess, sys, os, argparse
from pathlib import Path
from build import build, group, base
sources=['Bounds','Sign','Warrant','Lattice','Thin','Ears','Certificate',
         'Linking','Finish','Measured','Realization']
def regenerate():
    for args in (['tables.py','01234567','2','6'], ['late.py','01234567','8'],['finals.py']):
        subprocess.run([sys.executable,'-E','-B','-S',*args],cwd=base,check=True)
def verify_body(jobs):
    rows=lambda word:[word+str(i)for i in range(8)]
    family=lambda word:sorted([p.stem for p in base.glob(word+'*x*.lean')],key=lambda n:-(base/(n+'.lean')).stat().st_size)
    for name in sources:build(name)
    group(rows('Rows'),jobs)
    group(rows('Final'),jobs)
    group(family('Cut')+family('Ear'),jobs)
    group(rows('Covered')+rows('Done'),jobs)
    build('Classification')
    build('Sharp')
    build('Model')
    build('Diagram')
    lines=(base/'Diagram.txt').read_text(encoding='utf8').splitlines()
    for name in ('six_or_strict','both_examples'):
        key=f"'Disk.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if key not in lines:raise ValueError('unexpected axiom report '+repr(lines))
        print(key)
    if len(list(base.glob('*.lean')))!=286:raise ValueError('source count')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--regenerate',action='store_true')
    a=p.parse_args()
    print(subprocess.check_output([os.environ.get('LEAN_CLI','lean'),'--version']).decode().strip())
    if a.regenerate:regenerate()
    verify_body(a.jobs)
    print('PASS finite unit-diagram exhaustion',flush=True)
