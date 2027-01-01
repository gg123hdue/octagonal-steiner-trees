"""Check three theorem types in the Lean 4.37.1 export, ignoring binder names.

This compares applications, constants, numerals, quantifiers and bound
variables. It ignores universe levels and binder annotations. Use
check_kernel.py to check proofs and the identity of the archive.
Requires Python 3.11+ and about 600 MB of temporary disk space.
"""
import argparse
import json
import lzma
import tempfile
from array import array
from functools import cache
from pathlib import Path


def nat(n):
    return ("OfNat.ofNat", "Nat", n, ("instOfNatNat", n))


def real(n):
    cast = ("Nat.instAtLeastTwoHAddOfNat", nat(n-1), ("Nat.instNeZeroSucc", nat(n-2)))
    return ("OfNat.ofNat", "Real", n, ("instOfNatAtLeastTwo", "Real", n, "Real.instNatCast", cast))


def criterion(outer):
    # Under the existential, #0 is k. Outer n is #1 or #2, counting proofs too.
    positive = ("LT.lt", "Nat", "instLTNat", nat(0), "#0")
    product = ("HMul.hMul", "Nat", "Nat", "Nat", ("instHMul", "Nat", "instMulNat"), nat(5), "#0")
    rhs = ("HAdd.hAdd", "Nat", "Nat", "Nat", ("instHAdd", "Nat", "instAddNat"), product, nat(1))
    return ("Exists", "Nat", ("lam", "Nat", ("And", positive, ("Eq", "Nat", outer, rhs))))


def minimum(ratios, outer):
    least = ("IsLeast", "Real", "Real.instLE", (ratios, outer), "#0")
    return ("Exists", "Real", ("lam", "Real", least))


def expected():
    numerator = ("HAdd.hAdd", "Real", "Real", "Real", ("instHAdd", "Real", "Real.instAdd"),
                 real(7), ("Real.sqrt", real(2)))
    div = ("instHDiv", "Real", ("DivInvMonoid.toDiv", "Real", "Real.instDivInvMonoid"))
    alpha = ("HDiv.hDiv", "Real", "Real", "Real", div, numerator, real(10))
    member = ("Membership.mem", "Real", ("Set", "Real"), ("Set.instMembership", "Real"),
              ("Oct.ratiosAt", "#0"), alpha)
    big = ("LE.le", "Nat", "instLENat", nat(6), "#0")
    return {
        "Oct.fixed_attainment": ("forallE", "Nat", ("Iff", member, criterion("#1"))),
        "Oct.fixed_nonattainment": ("forallE", "Nat", ("forallE", big,
            ("forallE", ("Not", criterion("#2")), ("Not", minimum("Oct.ratiosAt", "#3"))))),
        "Oct.fixed_tree_minimum": ("forallE", "Nat", ("forallE", big,
            ("Iff", minimum("Oct.treeRatiosAt", "#2"), criterion("#2")))),
    }


def read_types(path, wanted):
    names, roots = {0: ""}, {}
    offsets = array("Q")
    # Store raw expression records on disk. Decode only the three type graphs.
    with tempfile.TemporaryFile() as records, lzma.open(path, "rb") as source:
        pos = 0
        for line in source:
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                atom = row.get("str") or row["num"]
                prefix = names[atom["pre"]]
                part = atom["str"] if "str" in atom else str(atom["i"])
                names[row["in"]] = (prefix + "." if prefix else "") + part
            elif line.startswith(b'{"thm":'):
                thm = json.loads(line)["thm"]
                name = names[thm["name"]]
                if name in wanted:
                    if name in roots:
                        raise ValueError("Duplicate theorem: " + name)
                    roots[name] = thm["type"]
            elif b'"ie":' in line:
                offsets.append(pos)
                pos += records.write(line)
        if roots.keys() != wanted.keys():
            raise ValueError(f"Missing theorems: {sorted(wanted.keys() - roots.keys())}")

        @cache
        def decode(i):
            records.seek(offsets[i])
            row = json.loads(records.readline())
            if row["ie"] != i:
                raise ValueError(f"Unexpected expression order at {i}")
            if "bvar" in row:
                return f'#{row["bvar"]}'
            if "const" in row:
                return names[row["const"]["name"]]
            if "natVal" in row:
                return int(row["natVal"])
            if "app" in row:
                app = row["app"]
                head = decode(app["fn"])
                args = head if isinstance(head, tuple) else (head,)
                return (*args, decode(app["arg"]))
            for kind in ("lam", "forallE"):
                if kind in row:
                    binder = row[kind]
                    return (kind, decode(binder["type"]), decode(binder["body"]))
            raise ValueError(f"Unexpected expression at {i}: {row}")

        return {name: (i, decode(i)) for name, i in roots.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).resolve().parent / "Kernel" / "proof.ndjson.xz"
    parser.add_argument("archive", nargs="?", type=Path, default=default)
    wanted = expected()
    actual = read_types(parser.parse_args().archive, wanted)
    for name, typ in wanted.items():
        i, tree = actual[name]
        if tree != typ:
            raise ValueError(f"Type mismatch for {name} at expression {i}: {tree}")
        outer = "#1" if name == "Oct.fixed_attainment" else "#2"
        context = "negated existential" if name == "Oct.fixed_nonattainment" else "existential"
        print(f"PASS {name} (type {i}), inside {context}: 0 < #0 and {outer} = 5 * #0 + 1")
    print("Here #0 is the positive witness k. The left side of the equation is the outer n.")


if __name__ == "__main__":
    main()
