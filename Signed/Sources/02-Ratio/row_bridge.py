"""Case-level cross-audit of proof.py and circle.py (no third-party dependencies).

Run with python -B -S row_bridge.py PATH/TO/ratio [PATH/TO/Lean-Unit-Diagrams.zip].
Capture rows and individual ear readings by forwarding the two constructors;
compare all anchored positions, pressure ranges and residual feasibility, including
the rejected readings. This supplements, rather than replaces, the unbounded
closure proof.
"""

from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec
from itertools import accumulate
from sys import argv
from math import gcd
from zipfile import ZipFile
import re

if not __debug__:
    raise SystemExit("Run without -O.")
ROOT = Path(argv[1] if len(argv) > 1 else Path(__file__).resolve().parent)


def module(name):
    entry = spec_from_file_location(name, ROOT / (name + ".py"))
    data = module_from_spec(entry)
    entry.loader.exec_module(data)
    return data


p = module("proof")
c = module("circle")
if len(argv) > 2:
    with ZipFile(argv[2]) as ar:
        assert ar.read("circle.py") == (ROOT / "circle.py").read_bytes()
        assert b"theorem six_or_strict" in ar.read("Diagram.lean")
        print("The formal archive uses this circle.py.")
E = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def end(f):
    # Exact zero of a + b sqrt(2) + (d + e sqrt(2)) t.
    a, b, d, e = f
    z = d * d - 2 * e * e
    assert z != 0
    u, v = 2 * b * e - a * d, a * e - b * d
    g = gcd(u, v, z) * (1 if z > 0 else -1)
    return u // g, v // g, z // g


def qr(x):
    return x.a, x.b, x.d


def cint(IV):
    return None if IV is None else tuple(map(end, IV))


def pint(IV):
    return None if IV is None else tuple(map(qr, IV))


def toQ(l):
    assert l.p.d == l.d.d == 1
    return l.p.a, l.p.b, l.d.a, l.d.b


def fan(h, b, d, k, extra):
    # Walk through the six lattice rays until the inward compass ray lies
    # strictly inside the sector and the last ray points backwards.
    def sector(i):
        n, j = divmod(i, 6)
        return n * 8 + (0, 1, 2, 4, 5, 6)[j] - k

    while d <= sector(h):
        d += 8
    while d - 8 > sector(h):
        d -= 8
    last = h
    while last % 6 != b or sector(last) < d:
        last += 1
    assert 0 < last - h <= 12
    return last - h + 6 * extra


def decode_lean(payload):
    """Restricted parser for a single closed Box literal in RowsK.lean."""
    tokens = []
    for match in re.finditer(r"\s+|\-?[0-9]+|[⟨⟩,()\[\]]|form|\.tip|\.merge|.", payload):
        token = match.group()
        if not token.isspace():
            tokens.append(token)
    tokens.reverse()

    def read():
        a = tokens.pop()
        if a in ("⟨", "["):
            b = {"⟨": "⟩", "[": "]"}[a]
            pieces = []
            if tokens[-1] != b:
                pieces.append(read())
                while tokens[-1] == ",":
                    tokens.pop()
                    pieces.append(read())
            assert tokens.pop() == b
            return tuple(pieces)
        if a == "form":
            return tuple(read() for _ in range(4))
        if a == "(":
            if tokens[-1] == ".tip":
                tokens.pop()
                x = ("tip", read())
            elif tokens[-1] == ".merge":
                tokens.pop()
                x = ("merge", read(), read(), read())
            else:
                x = read()
                assert type(x) == int
            assert tokens.pop() == ")"
            return x
        return int(a)

    result = read()
    assert not tokens
    return result


def check_archive(K, items):
    if len(argv) <= 2:
        return
    with ZipFile(argv[2]) as ar:
        payload = ar.read(f"Rows{K}.lean").decode("utf-8-sig")
    lines = [x for x in payload.splitlines() if x.startswith("def c")]
    assert len(lines) == len(items)
    specs = []
    for i, (line, item) in enumerate(zip(lines, items, strict=True)):
        declaration, data = line.split(" := ", 1)
        assert declaration == f"def c{K}_{i} : Box"
        if item.origin:
            a, b, j, _ = item.origin
            spec = "merge", j, specs[a], specs[b]
        else:
            spec = "tip", item.color
        specs.append(spec)
        expected = (item.color, item.root, item.cap, tuple(item.rim), spec), item.shape, item.force
        assert decode_lean(data) == expected, (K, i)


def audit(key):
    k, at_zero = key % 4, key < 4
    orig, orig1, peel = p.Row, p.pressure_one, c.peel
    pp, cc = [], []
    lhs = Counter()
    winding = Counter()
    rhs = Counter()

    def capture(*args):
        row = orig(*args)
        pp.append(row)
        return row

    def consume(k0, z, dirs, iv, extra):
        assert k0 == k
        sides = tuple(E.index(sub(x, y)) for x, y in zip(z[1:], z))
        counts = tuple(
            fan(sides[j], (sides[j - 1] + 3) % 6, dirs[j], k, extra[j])
            for j in range(1, len(z) - 1)
        )
        answer = orig1(k0, z, dirs, iv, extra)
        lhs[sides, dirs, counts, pint(iv), pint(answer)] += 1
        winding[sum(extra), int(answer is not None)] += 1
        return answer

    def compare(phase, A, counts, T):
        assert phase == [(s - k) % 8 for s in (0, 1, 2, 4, 5, 6)]
        initial = tuple(counts[1:-1])
        answer = peel(phase, A, counts, T)
        rhs[A.sides, A.dirs, initial, cint(T), cint(answer)] += 1
        return answer

    p.Row = capture
    p.pressure_one = consume
    c.peel = compare
    try:
        with redirect_stdout(StringIO()) as out:
            totals = p.run(k, at_zero)
        cc, pairs, largest = c.close(k, at_zero)
        check_archive(key, cc)
        survivors, final, shifts = c.finish(k, at_zero, cc)
        assert tuple(totals[j] for j in (0, 1, 2, 6, 7, 8)) == (
            len(cc),
            largest,
            pairs,
            final,
            shifts,
            len(survivors),
        )
    finally:
        p.Row = orig
        p.pressure_one = orig1
        c.peel = peel
    assert lhs == rhs, (key, (lhs - rhs).most_common(1), (rhs - lhs).most_common(1))
    # Canonicalize proof.py by moving its first leaf to the origin.
    location = c.lattice(k)

    def canon(row):
        a = row.z[0]
        translation = location(a)
        root = tuple(sub(toQ(f), u) for f, u in zip(row.J, translation, strict=True))
        coords = tuple(sub(z, a) for z in row.z)
        return (
            row.h,
            root,
            toQ(row.C),
            pint(row.I),
            pint(row.T),
            coords,
            row.dirs,
            row.turns,
            row.left,
            row.right,
        )

    def canon2(row):
        A = row.rim
        coords = tuple(accumulate((E[i] for i in A.sides), add, initial=(0, 0)))
        assert coords[-1] == A.end
        return (
            row.color,
            row.root,
            row.cap,
            cint(row.shape),
            cint(row.force),
            coords,
            A.dirs,
            A.turns,
            A.entry,
            A.exit,
        )

    ids = {canon2(row): i for i, row in enumerate(cc)}
    assert len(ids) == len(cc) == len(pp)
    correspondence = [ids[canon(x)] for x in pp]
    assert set(correspondence) == set(range(len(cc)))
    # The entries use different child anchors, not merely different order.
    table = {id(x): i for i, x in enumerate(pp)}
    for i, x in enumerate(pp):
        y = cc[correspondence[i]]
        if not x.children:
            assert not y.origin
            continue
        A, B, v = x.children
        left, right = (B, A) if x.h == 1 else (A, B)
        shift = sub(x.z[len(left.z)], x.z[0])
        edge = E.index(sub(x.z[len(left.z)], x.z[len(left.z) - 1]))
        assert y.origin == (
            correspondence[table[id(left)]],
            correspondence[table[id(right)]],
            edge,
            shift,
        )
    winners = []
    for line in out.getvalue().splitlines():
        if not line.startswith("P6 "):
            continue
        _, k1, a, b, x, y, _ = line.split()
        i, j = int(a), int(b)
        assert int(k1) == k
        shift = (int(x.strip("(,")), int(y.strip(")")))
        anchored = sub(sub(shift, pp[i].z[0]), pp[j].z[0])
        hit = correspondence[i], correspondence[j], anchored
        winners.append(hit)
        print("join", key, (i, j, shift), "->", hit)
    assert sorted(winners) == sorted(survivors)
    nread = sum(lhs.values())
    nbad = sum(n for j, n in lhs.items() if j[-1] is None)
    if not at_zero:
        assert nread - nbad == len(pp) - 3
        assert not any(laps and passed for laps, passed in winding)
    print(
        "mode",
        key,
        "rows",
        len(pp),
        "readings",
        nread,
        "failed readings",
        nbad,
        "wind/ok",
        sorted(winding.items()),
        flush=True,
    )
    return len(pp), nread, nbad


if __name__ == "__main__":
    totals = tuple(map(sum, zip(*(audit(key) for key in range(8)))))
    assert totals == (398, 2260, 1901)
    if len(argv) > 2:
        print(
            "PASS. All",
            totals[0],
            "Lean cells decoded and compared, including specs and intervals.",
        )
    print("PASS. Matched rows, individual readings, failed readings:", totals)
