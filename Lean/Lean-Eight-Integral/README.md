# Eight-site maximum and first integral corrections in Lean 4

The proposition Four.sharp_estimate in Sharp.lean is about the *expressions*. It has no dependency on the disk program, the plane checker or any optimizer. This archive fixes the row numbering of the eight-site manuscript, starting at zero.

## Reproduce

Use Lean 4.37.1 and Python 3.10 or newer. From this directory run

    python -B -S run.py --jobs 3

Use --lean with the path to a specific Lean executable if necessary. No mathlib or Lake project is needed. The driver uses an empty temporary directory for the compiled objects. It verifies the manifest, checks the coefficient transcription independently and runs Lean on the source files. The toolchain file pins the compiler. A reference run is recorded in checked26.log. The local Lean output reports only propext, Classical.choice and Quot.sound for the displayed results. The closed arithmetic tests use kernel reduction.

## Formal statements

Let r be nonnegative with r² = 2 in a linearly ordered commutative ring. Let x be an ordered, nonnegative seven-tuple. L is the minimum of the 98 base rows. For each exceptional i in {40,41,43}, W_i is the minimum of the other base rows together with the two replacement rows 98,99 for that i. Set P = max(L,W_40,W_41,W_43). B_i is the maximum of switch rows 100,101 for i=40,43, or the single row 100 for i=41. Set Q = max(L, max_i min(W_i,B_i)).

The names DiskBarrier, RepairCap and CorrectionCap denote l ≥ L, s ≤ P and s ≤ Q respectively, written with order comparisons. IsDiskEnvelope, IsRepairEnvelope and IsPlaneEnvelope assert exact equality. A common factor of 328440 clears the denominators of all price rows. See Rows8.lean for the concrete numbers and link_rows.py for the external comparison to the coefficient data. The two independent normalizations of x and cost used below leave the ratios unchanged.

* In Sharp.lean, Four.sharp_estimate proves l > 0 and 78319(s−l) ≤ (87558−61904r)l when x₇ > 0, l ≥ L(x) and s ≤ P(x). At equality s > 0 and (306+103r)x = 2sY. The three slack identities, coefficient signs and seven recovery identities are checked in the kernel.
* In AtPeak.lean, Four.sharp_at_y proves L(14Y)=1754+995r, Q(14Y)=2142+721r and equality in the preceding estimate. Here Y=(12+4r,30−r,38−r,38−r,38−r,57−2r,57−2r). In particular the maximum is an equality for Q/L over the real ordered cone off zero, and the necessary ray condition rules out strict lists.
* In Example9, Example36 and Example134, the three concrete values L,Q,P are certified. The inputs are scaled by 14, 28 and 28, respectively. The source names beginning with v give the actual vectors. The examples disprove the identity P=Q even on strictly increasing lists. The next ten modules unscale them, and establish both minimality and uniqueness.

## First integral witnesses

Let the increments z be nonnegative integers, with input x their list of prefix sums. In each row of this table, among all inputs satisfying the comparison, the bound on the last entry is achieved for exactly the displayed tuple. The same tuple is the only solution with last entry at most the bound.

| Comparison | Least last entry | Only minimizer |
| -- | --: | -- |
| Q<P | 9 | 2,5,6,6,7,9,9 |
| L<Q<P | 36 | 9,18,22,22,25,36,36 |
| Q<P and strict increases | 134 | 35,97,100,101,126,133,134 |

Theorems Four.Lattice.minimal9, minimal36, minimal134 in Minimal.lean prove biconditionals in terms of the seven increments. The assumptions include a reciprocal of 14 or 28, respectively, to descend from the denominator-cleared witnesses. This holds in particular over the reals. No condition x₁>0 is needed, even in the third row. Threshold.lean proves the necessary part without the reciprocal assumption.

* Failure.lean shows that one of three chambers must have all the necessary strict comparisons. In the middle case a switch must also exceed its own base row.
* Round.lean gives sound integer cuts by upper rounding of the seven suffix coefficients of each comparison. Inequality.lean checks the row indices and signs. One unit on the right comes from strict positivity of an integer.
* Combine.lean proves a verifier for binary splits of an integer and nonnegative combinations. A surviving point leaf is allowed only when all seven coordinates are pinned. Deriv9.lean, Deriv36.lean and Deriv134.lean use that verifier with kernel reduction. The data occupy eleven finite certificates, with 162 splits, 170 contradiction leaves and three point leaves.
* For a separate Python replay, run python -B -S thresholds.py. The script reads thresholds.json with no optimization and constructs drawings using evaluate.py. The optional make_thresholds.py emits the data again using integer arithmetic. Run the generator only in a scratch copy because it rewrites thresholds.json. Lean reads no proof data at runtime. The Python replay and generator are not trusted by the Lean kernel.

## Boundary of the result

To apply the maximum theorem to the actual disk and plane costs, one needs the comparisons D≥L, F≤P and equality for D and F at the peak. These are external mathematical and computational arguments. Neither a formal proof of the disk reduction, nor a formal check of the large search, nor an all-cardinality ratio theorem is asserted. Conversely, a single drawn tree of length Q(x)<P(x) refutes the conjectural geometric formula F=P without needing the general lower bound F≥Q. The drawing checks are supplied separately.
