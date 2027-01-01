"""Run the minimum-support and complete seven-atom checks.

Usage: python -B -S verify_support.py [--minimum-only] [--catalog new-file].
Use GNU C++17 with __int128. CXX may name a specific compiler binary.
"""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

if not __debug__ or sys.version_info<(3,11):
    raise SystemExit('Use Python 3.11+ with assertions enabled.')
root = Path(__file__).resolve().parent


def py(name,*args):
    subprocess.run([sys.executable,'-B','-E','-s','-S',root/name,*args],check=True)


def cpp(temp,name,*args):
    target = temp/(name+('.exe' if os.name=='nt' else ''))
    subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17','-ftrapv',
                    '-fsanitize=undefined','-fsanitize-undefined-trap-on-error',
                    root/(name+'.cpp'),'-o',target],check=True)
    subprocess.run([target,*args],check=True)


def run():
    p=ArgumentParser()
    g=p.add_mutually_exclusive_group()
    g.add_argument('--minimum-only',action='store_true')
    g.add_argument('--catalog',type=Path,help='new output file for all 16116 laws')
    args=p.parse_args()
    if args.catalog and args.catalog.exists():
        p.error('The catalogue file already exists.')
    with TemporaryDirectory(dir=root) as folder:
        tmp=Path(folder)
        cpp(tmp,'six_exclusion')
        if args.minimum_only:
            py('seven_witness.py')
        else:
            data=tmp/'candidates.txt'
            cpp(tmp,'seven_candidates',data)
            py('count_seven.py',data,*([args.catalog] if args.catalog else []))

if __name__=='__main__':
    run()
