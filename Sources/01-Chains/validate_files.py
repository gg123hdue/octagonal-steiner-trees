"""Verify every file listed in SHA256SUMS. No network or third-party packages."""
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
manifest=(root/'SHA256SUMS').read_text(encoding='ascii').splitlines()
seen=set()
for row in manifest:
    expected,name=row.split('  ',1)
    path=(root/name).resolve()
    if path in seen or root not in path.parents or not path.is_file():
        raise SystemExit('Invalid path '+name)
    seen.add(path)
    if sha256(path.read_bytes()).hexdigest()!=expected:
        raise SystemExit('SHA-256 mismatch for '+name)
if not seen:raise SystemExit('Empty manifest')
print('Verified',len(seen),'SHA-256 digests.')
