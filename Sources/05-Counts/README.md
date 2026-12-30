# Counting shortest networks at equality in the regular octagonal plane

Start with Octagonal-Counts.pdf. It is an English research
manuscript with its LaTeX sources and exact checks in this directory.

## Scope

The paper takes Theorems 1, 2 and 14 of the companion manuscript
*The Steiner ratio of the regular octagonal plane and all equality
networks* (Octagonal-Ratio.pdf) as its structural
input. Section 1 states the needed facts. The accompanying checks do
not certify the companion paper. As statements counting admissible
block decompositions the results stand independently.

* Theorems 1 and 2 give a linear candidate count, a recognition rule and
  a multiplicity bound for arbitrary scales.
* Theorem 4 identifies every decomposition of each rectangular array
  with a marking of a grid giving a tree. Corollary 5 proves that
  65k-4 terminals yield at least 3607666510062603 times 92^(k-10)
  networks for every k >= 10.
* Theorem 7 establishes existence of two exponential growth rates.
  Per terminal the rate is at least 92^(1/65) > 1.072 both for the
  single-scale model lattice and for arbitrary single-scale equality
  sets. The unrestricted lower limit is at least as large.
* Theorem 8 gives exact all-size maxima in bounded lattice strips. The
  horizontal and sheared row coordinates in Section 3 are different.
  These strip maxima are not upper bounds for arbitrary sets.

The exact growth constants and the existence of the unrestricted
growth limit are open here. This is a research manuscript prepared
with substantial AI assistance. Neither peer review nor formal proof
of all arguments is claimed. The paper takes no position on priority.
Bibliographic entries and links are in the paper.

## Small check of the main growth bound

From this directory, use Python 3.10 or later with assertions enabled.

    python -B -S arrays.py

This file has no dependencies outside the Python standard library.
It constructs the matrix from the two edge rules, takes ten successive
matrix-vector products and checks the exact inequality between the last
two vectors. The retained width-12 graph has 16219 states and 966941
edges. The smallest coordinate of A v - 92 v is 33242242678027.
The two-column example is checked against the closed recurrence.

## Complete verification

    python -B -S check.py

The expected log is checked.txt. The final line must read ALL CHECKS
PASSED. Avoid python -O, which would disable the assertions.
The full run uses standard Python only. Allow several minutes and
sufficient memory for the largest diagonal strip state graph.

The component checks can also be run individually.

    python -B -S strips.py
    python -B -S examples.py

strips.py generates the strip graphs and verifies the three induction
arguments of Sections 8 and 9. In the largest case it computes 2771788
short prefix records and tests 2543125 comparisons for 361547 vector pairs.
Every numerical comparison is an integer comparison. The factor 262/100
merely proposes a pairing. The proof separately verifies each resulting
inequality using the exact quadratic test of Section 9.3.

examples.py constructs witnesses and checks direct incidence. It also
uses ambient.py for a separate count on selected examples. This search
uses exact quadratic coordinates, Kruskal thresholds and the geometric
central-edge test. It does not use a transfer bound to prune the search.
It is exponential and is intended for checks on small examples.

## Typesetting and integrity

The diagram sources are included. A normal LaTeX installation with
TikZ, microtype, caption and hyperref suffices. To regenerate the
diagrams optionally run python -B -S diagrams.py first. To build use

    pdflatex -interaction=nonstopmode -halt-on-error -jobname=Octagonal-Counts main.tex
    pdflatex -interaction=nonstopmode -halt-on-error -jobname=Octagonal-Counts main.tex

SHA256SUMS contains digests of all distributed files except the digest
list itself. Check the extracted files before regenerating any of them.

    python -B -S integrity.py

The TeX sources are split by mathematical topic. The main file contains
the structural assumptions and the main theorem. The remaining files
follow the order of the input directives in main.tex. The generated
diagrams depict block hulls, sites and the auxiliary graph on array
indices. They are not renderings of shortest network geometries.
