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
    for p in here.rglob('*.lean'):
        if p.relative_to(here).as_posix() not in found:raise ValueError('extra source '+p.name)
    print('PASS manifest',len(found),'source files and records')
if __name__=='__main__':
    verify()
