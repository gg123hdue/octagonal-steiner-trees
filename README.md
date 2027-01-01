# Octagonal Steiner trees

## Signed preprints

Siyuan Huang · The Chinese University of Hong Kong

| Paper | Current signed manuscript | Pages | Reproducibility materials |
| --- | --- | ---: | --- |
| 01 | [Octagonal Steiner trees and the four-point conjecture](Signed/01-Octagonal-Chains.pdf) | 25 | [Exact checks and TeX](Signed/Sources/01-Chains/) · [Lean](Lean/Lean-Four-Six/) |
| 02 | [The Steiner ratio of the regular octagonal plane and all equality networks](Signed/02-Octagonal-Ratio.pdf) | 103 | [Code and TeX](Signed/Sources/02-Ratio/) · [Lean 4 proof index](Signed/Proof-index.md) · [Kernel verification](Signed/Kernel/report.json) |

The [signed release](Signed/README.md) includes the formal proof of the
sharp ratio $(7+\sqrt{2})/10$, its equality criterion and a separate
unit-diagram supplement. The independent kernel checked 60,873 declarations
in the export of the 627 named targets of Paper 02, checkpoint 36.
The release guide distinguishes formal statements from finite computations
and provides commands to reproduce both.

## Earlier anonymous collection

These six PDFs and their supporting files preserve the earlier versions.
The links and commands below refer to that collection.

| No. | Manuscript (PDF) | Pages |
| ---: | --- | ---: |
| 01 | [Octagonal Steiner trees and the four-point conjecture](01-Octagonal-Chains.pdf) | 22 |
| 02 | [The Steiner ratio of the regular octagonal plane and all equality networks](02-Octagonal-Ratio.pdf) | 26 |
| 03 | [A sharp disk-to-plane inequality for eight terminals in the regular octagonal norm](03-Eight-Prices.pdf) | 34 |
| 04 | [Two lists and a missing separation in the regular octagonal norm](04-Eight-Deficits.pdf) | 16 |
| 05 | [Counting shortest networks at equality in the regular octagonal plane](05-Octagonal-Counts.pdf) | 13 |
| 06 | [Multiplicity and flexibility of octagonal Steiner minima with prescribed spanning lengths](06-Plane-Minimizers.pdf) | 47 |

### Code, certificates and proofs

| Paper | Programs and data | LaTeX entry point | Lean 4 supplement |
| --- | --- | --- | --- |
| 01 | [Exact checks](Sources/01-Chains/checks/) · [ZIP](Sources/01-Chains.zip) | [paper.tex](Sources/01-Chains/tex/paper.tex) | [Four and six points](Lean/Lean-Four-Six/) |
| 02 | [Diagram tests](Sources/02-Ratio/) · [ZIP](Sources/02-Ratio.zip) | [main.tex](Sources/02-Ratio/main.tex) | [Unit diagrams](Lean/Lean-Unit-Diagrams/) |
| 03 | [Ordered profiles](Sources/03-04-Profiles/) · [ZIP](Sources/03-04-Profiles.zip) | [paper/main.tex](Sources/03-04-Profiles/paper/main.tex) | [Integral comparisons](Lean/Lean-Eight-Integral/) |
| 04 | [Shared with 03](Sources/03-04-Profiles/) | [trade/main.tex](Sources/03-04-Profiles/trade/main.tex) | — |
| 05 | [Counting](Sources/05-Counts/) · [ZIP](Sources/05-Counts.zip) | [main.tex](Sources/05-Counts/main.tex) | — |
| 06 | [Minimizer queries](Sources/06-Minimizers/) · [ZIP](Sources/06-Minimizers.zip) | [plane-minimizers.tex](Sources/06-Minimizers/plane-minimizers.tex) | — |

Each directory has a README. Source files are available for browsing, and the adjacent ZIP contains the same files for isolated replay. See [verification scope](Verification.md) for the distinction between geometric arguments, finite checks and formal proofs. Paper 06 cites earlier geometric notes that are outside this code release. The papers describe the contributions of OpenAI Codex.

### Reproduce the earlier results

From the repository root, use Python 3.11 or later with assertions enabled. Check file integrity, then run the exact tests for the first paper with the standard library.

    python -B -S -X utf8 verify_collection.py
    python -B -S -X utf8 verify_collection.py --full --only 01

For the larger checks use the following options separately.

    python -B -S -X utf8 verify_collection.py --quick
    python -B -S -X utf8 verify_collection.py --full
    python -B -S -X utf8 verify_collection.py --lean --jobs 3

The full enumeration requires GNU C++17 with signed 128-bit integers and undefined-behavior traps. The formal proofs use Lean 4.37.1. Set CXX or LEAN_CLI to the corresponding executable if needed. Runs use temporary directories. To compile a manuscript, change to the folder containing the linked TeX entry point and run pdfLaTeX on it three times.
