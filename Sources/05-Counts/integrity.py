"""Check all listed SHA-256 digests in the distributed source package."""
from hashlib import sha256
from pathlib import Path

base = Path(__file__).resolve().parent
lines = (base/"SHA256SUMS").read_text(encoding="ascii").splitlines()
if not lines:
    raise SystemExit("Empty digest list")
for line in lines:
    expected,name = line.split("  ",1)
    if Path(name).name != name:
        raise SystemExit("Invalid member name")
    if sha256((base/name).read_bytes()).hexdigest() != expected:
        raise SystemExit("Digest mismatch in "+name)
print(len(lines),"files verified")
