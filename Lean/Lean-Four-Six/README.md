# Four and six terminals in the octagonal norm

This folder contains the complete Lean source of the finite and coordinate parts of the comparison. It uses Lean 4.37.1 and its standard library. No tactic relies on native code evaluation. All large Boolean computations are proved with `decide +kernel`. You need Python 3.10 or later only to automate the build. From this directory run

    python -B -S run.py --jobs 4

Use `--lean PATH` to select a local Lean 4.37.1 binary. The script verifies the included SHA-256 manifest, builds all 78 modules from source using a temporary import directory and inspects the dependency reports. The `--jobs` option covers independent chunks of 512 test words. One five-worker Windows run took about 12 minutes. The transcript records a clean run before packaging. The choices of witnesses and their packed binary digits need not be trusted. Mistakes in a guess lead to a failed kernel check. Timing is machine dependent.

## Reading the statements

The coefficients range over a linearly ordered commutative ring with a positive element r satisfying r²=2. This includes the real numbers. In Lean the hypotheses are given by the classes in `Rotation.lean`. No division by a variable is needed. All theorems are in namespace `Four`.

* `Dual.lean` defines the eight projections, `Bound` and `Cost`. Their maximum at (x,y) is max(|x|,|y|)+(r−1) min(|x|,|y|). In `Network.lean`, `Arm` means that every projection of an oriented edge displacement is bounded by its stated cost. `Distance` adds attainment on at least one projection.
* `Span.lean` lists all sixteen spanning sums as `SpanningLower`, in the order XY, XZ, XW, YZ, YW, ZW. The only three-edge subsets of the six pairs omitted are the four triangles. It proves the threshold lemma used in the weighted estimate.
* `Four.four_site` in `Rotation.lean` proves (15+2r)m ≤ 21(A+B+C+D+E) whenever 0 ≤ m is a lower bound for these sixteen sums of exact pair costs. A through E dominate the five arm lengths XP, YP, ZT, TW, PT. The four sites and the two junctions are arbitrary. The deduction first applies `four_supports` to the 8⁵ normalized support words, then removes the normalization by a scaled rotation.
* `Examples.lean` proves the strict comparison 10(A+B+C+D+E) > (7+r)m for positive m. It also gives two exact witnesses. In both, `Separated` bounds every distinct pair from below, and `UnitPath` certifies the path in increasing index order. Each spanning tree has n−1 distinct-label edges, so the path proves its MST value. The four-site set uses the short paper's scale times 14. Its separation is 14, the MST is 42, and the exhibited cost 30+4r realizes the four-site bound.
* The six-site example uses twice the short paper's scale. Its minimum separation is 4, so its MST is 20. `SixCertificate.lean` checks both shapes and all 720 permutations of the six labels for each shape. `Sites.lean` proves that the recursive permutation test covers every list permutation. `Six.lean` transfers each exact force certificate to arbitrary coordinates of the four junctions.
* In `Four.six_site`, the path shape has successive free vertices P,S,T,U and attaches the pairs ab, ef at the two ends, with c at S and d at T. The star has central T and three cherries ab, cd, ef at P,S,U. On both, the variables l through z bound all nine edge lengths. For the principal path the lower bound is 14+2r. For every other labelled binary topology it is 16+r.
* `Four.six_optimum` in `Optimum.lean` combines these bounds and a concrete placement. It asserts the exact minimum 14+2r over `Admits₆`. Thus the displayed six-site cost divided by 20 is (7+r)/10. It is strictly below the four-site bound (15+2r)/21. `strict_constants` also compares it to (2+r)/4.

## What remains a paper argument

The first paragraph here identifies the combinatorial interpretations used by the paper. An MST has n−1 edges. For four sites its possible edge triples are precisely the sixteen above. The maximum of the projections is the norm by taking the sign and larger coordinate. These interpretations are not statements about a separate graph library in the formal development.

In an arbitrary connected finite network delete cycles, remove unmarked leaves and suppress unmarked degree-two vertices by the triangle inequality. Give each internal terminal its own incident zero edge and resolve degrees above three using zero edges. These operations never increase cost. For four leaves the two free vertices must be joined and each adjacent to two leaves. For six leaves there are four free vertices. Their induced tree is a path or a star. This justifies the families quantified in the formal statements. This elementary graph argument, passage to the classical ratio and attribution of conjectures use the accompanying paper. This package alone gives no all-cardinality bound, equality classification for arbitrary four sites, local stability estimate or eight-site disk theorem.
