"""SHA-256 audit of the extracted files in this directory."""
from hashlib import sha256
from pathlib import Path
root=Path(__file__).resolve().parent
seen=set()
for line in (root/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
    h,n=line.split('  ',1)
    p=(root/n).resolve()
    if p in seen or root not in p.parents or sha256(p.read_bytes()).hexdigest()!=h:
        raise SystemExit('Hash or path mismatch: '+n)
    seen.add(p)
if not seen:
    raise SystemExit('No manifest entries')
print('All',len(seen),'listed SHA-256 hashes match.')
