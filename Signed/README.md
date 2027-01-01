# Octagonal Steiner trees · Signed preprints

Siyuan Huang · The Chinese University of Hong Kong

| Paper | Signed manuscript | Pages | Sources and exact checks | Lean 4 |
| --- | --- | ---: | --- | --- |
| 01 | [Octagonal Steiner trees and the four-point conjecture](01-Octagonal-Chains.pdf) | 25 | [Browse](Sources/01-Chains/) · [ZIP](Sources/01-Chains.zip) | [Four and six terminals](../Lean/Lean-Four-Six/) |
| 02 | [The Steiner ratio of the regular octagonal plane and all equality networks](02-Octagonal-Ratio.pdf) | 103 | [Browse](Sources/02-Ratio/) · [ZIP](Sources/02-Ratio.zip) | [Proof index](Proof-index.md) · [Sources](Lean/) · [ZIP](Lean-Octagonal-Ratio.zip) |

The first paper compares a six-terminal example with the best ratio for at
most four terminals. The second proves the sharp ratio $(7+\sqrt{2})/10$
over all finite terminal sets with at least two distinct points. It also
classifies equality and describes how the terminal set can be recovered
from a minimizing network at equality. The largest relative saving over
the minimum spanning tree is $(3-\sqrt{2})/10$.

These are research preprints. The manuscripts describe the use of AI in
their preparation. This folder contains the 25-page revision of Paper 01
and the eighth manuscript checkpoint of Paper 02. The [earlier anonymous
collection](../README.md#earlier-anonymous-collection) has separate versions
and separate supporting files.

**Paper 02, p. 92.** In the proof of Theorem 47, the
[reference to Proposition 46](Sources/02-Ratio/short-components.tex#L186)
should read [Lemma 46](Sources/02-Ratio/short-components.tex#L4) (p. 91).
The number and the linked result are correct. The signed manuscript and
its source archive preserve the original wording.

## What was checked

| Check | Result | Evidence |
| --- | --- | --- |
| PDF reconstruction | Both PDFs matched the sources byte for byte with the reference TeX installation | [Script](rebuild_pdfs.py) · [Hashes](SHA256SUMS) |
| Paper 01 finite computations | Exact certificates, negative controls and supplementary tests passed | [Run record](Evidence/first-checks.json) |
| Paper 01 formal supplement | 78 Lean modules compiled from source | [Build log](Evidence/first-lean.txt) |
| Paper 02 finite computations | All 32 commands passed | [Run record](Evidence/second-checks.json) |
| Paper 02 formal proof, checkpoint 36 | 1,431 modules, 627 named targets, 60,873 declarations checked by the independent kernel | [Record](Kernel/report.json) · [Statements](Kernel/statements.txt) · [Axiom lists](Kernel/axioms.txt) |
| Paper 02 unit diagrams and pressure | 294 source modules and an entry module, with 27 named targets and 8,026 declarations checked by the independent kernel | [Sources](Lean-Unit-Diagrams/) · [ZIP](Lean-Unit-Diagrams.zip) · [Record](Evidence/unit/report.json) · [Statements](Evidence/unit/statements.txt) |

The [proof index](Proof-index.md) links each source declaration with its
[Lean display](Kernel/lean-types.txt) and the raw independent kernel output.
The formal check establishes the exported statements under their hypotheses. Readers can assess the correspondence with
the geometry by comparing the cost definitions in the finite-tree
statements with the manuscript. The main formal proof uses the standard
axioms of propositional extensionality, classical choice and quotient
soundness.

The independent printer sometimes gives different bound variables the
same name. For instance, in [the fixed-order theorem](Lean/Proofs/OctFiniteClassification.lean#L31)
the order is $n$ and the witness is $k$. For $n \ge 6$ the infimum is
attained exactly when $n=5k+1$ for a positive integer $k$. The raw display
prints both names as `n`. The [binding check](check_binders.py) reads the
actual variable references in the export for three related theorems.
The [proof index](Proof-index.md) explains the difference.

The pressure supplement works with an admissible diagram at equality.
It includes a check of all 512 masks on the nine contact edges. Its
statements have their own hypotheses. The Python and C++ computations
for distributions on larger assemblies have a separate scope. The two
Lean packages share 286 source modules, so their module counts overlap.
The Paper 01 supplement is identical to the copy already in this
repository. Its formal scope covers the finite and coordinate comparisons.
The strip and local stability arguments have separate proofs.

## Verification options

Use Python 3.11 or later with assertions enabled. Run the commands below
from this directory. File integrity and finite computations are separate
checks. The first command compares the listed files and nested archives.
The second also runs the exact checks for Paper 01 and the three
one-block certificate checks for Paper 02. With the earlier diagram archive
in place it additionally [compares all 398 diagram cells](Evidence/row-bridge.txt)
against the Python model and verifies that the 286 shared Lean files match.

    python -B -E -S -s verify_signed.py
    python -B -E -S -s verify_signed.py --sample

### Check the exported proof without mathlib

Keep [the compressed proof](Kernel/proof.ndjson.xz), the Kernel records,
the Lean source directory and the checker in their relative locations.
Use `nanoda_bin` from Lean 4.37.1. If it is outside PATH, pass
`--nanoda /path/to/nanoda_bin`. Allow about 600 MB of temporary disk
space for the uncompressed export and several GB of memory.

    python -B -E -S -s check_kernel.py --inspect-only
    python -B -E -S -s check_kernel.py --jobs 3
    python -B -E -S -s check_binders.py

The first command checks the export digest, declaration records, permitted
axioms and the correspondence with the aggregate theorem list. The second
also invokes the external kernel and compares all 627 printed statements
with the reference. The archive contains a full export including the
dependencies of the named targets. The third command separately checks
three type expressions, ignoring display names and universe levels.

### Rebuild the proofs from source

See [Lean/README.md](Lean/README.md) for the compiler, mathlib pin and
package layout. With a standalone mathlib checkout at the pinned commit,
including its downloaded caches, run

    python -B -E -S -s Lean/verify.py --mathlib /path/to/mathlib4 --jobs 3 --external --out rebuilt
    python -B -E -S -s show_types.py --mathlib /path/to/mathlib4 --out rebuilt

The output directory must be new for the first command. It builds the local
sources there, reports the axioms used, exports the targets and runs
`nanoda_bin`. The second command reads that build and compares Lean's
`#check` output with the archived text. The separate diagram package and the formal comparison for
Paper 01 need Lean 4.37.1 and its standard library. They have no mathlib
dependency.

    python -B -E -S -s Lean-Unit-Diagrams/verify.py --external --jobs 2
    python -B -E -S -s ../Lean/Lean-Four-Six/run.py --jobs 2

### Run all 32 finite checks for Paper 02

The checks use Python and GNU C++17 with signed 128-bit integers.
Set `CXX` to the compiler path when needed. The driver runs in a temporary
copy. It writes `audit.json` in the working directory, so run it from
a fresh folder to preserve any earlier results.

    mkdir replay
    cd replay
    python -B -S ../replay_ratio.py ../Sources/02-Ratio

### Rebuild the manuscripts

Use [paper.tex](Sources/01-Chains/tex/paper.tex) and
[main.tex](Sources/02-Ratio/main.tex) as the entry points. The following
command from `Signed/` reproduces the reference procedure in temporary
folders. It uses three pdfLaTeX passes per article, TeX Live 2024,
`SOURCE_DATE_EPOCH=1798675200` and `FORCE_SOURCE_DATE=1`. Other package
or font versions can change the PDF bytes.

    python -B -E -S -s rebuild_pdfs.py

The archived article folders retain their original READMEs. The formal proofs of
the Paper 02 results listed in the index are in `Signed/Lean/`.
The pressure supplement is in `Signed/Lean-Unit-Diagrams/`. For Paper 01
the companion [Lean archive](../Lean/Lean-Four-Six.zip) matches the
one distributed with the signed version.
