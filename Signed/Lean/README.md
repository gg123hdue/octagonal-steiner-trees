# Sharp octagonal Steiner ratio and all minimizing images at equality

The list of imports for this release is in Proofs/Aggregate.lean.
The conventional finite-tree statement is Oct.finite_equality in
Proofs/OctEquality.lean. It classifies the terminal sets that attain
the ratio, with no restriction on cardinality or position. An equality
layout is a recursive assembly of similar copies of the six-point
model meeting at single terminals. The test in OctLatticeLayout.lean
uses the maximum of the two bottleneck values across each join.
Oct.sizes and Oct.spectrum characterize cardinalities and multisets
of positive minimum-spanning-tree edge lengths at equality.
These conclusions do not assert uniqueness of the minimizing network.

Proofs/OctConstant.lean states the unrestricted sharp constant and
its saving convention. Oct.marked_disk treats weak developments on
abstract marked disks. The terminal MST uses only actual terminals.
The disk price uses bottlenecks over all labels. Proofs/OctFirstSix.lean
gives a uniform improvement below six terminals.

To follow the final induction, see OctSectors.lean, OctGermRule.lean
and BridgeGuardSector.lean. The contradiction in OctGermContradiction.lean
uses two selected contacts and the half-plane barrier on the original
weak disk. OctLatticeClassification.lean transfers the irreducible case
to the spectrum. No floating point or enumeration file enters the
trusted proof terms.

## Secondary selection

The planar branch uses Chosen dist chord s K, which compares the sum
of Euclidean chord lengths among all finite networks of minimum
octagonal cost. Oct.Direct.pruned_choice supplies a positive, reduced
choice. Oct.Direct.secondary_selection gives a four-leaf cross or a
common signed frame, for any reduced chosen network having only
terminal leaves. The hypotheses are on the network itself.
Oct.Direct.equality_selection excludes the cross at sharp equality.
The single frame describes all original vertices on the given topology.
See FullPlacement in OctDirectFullShape.lean and the statement of
Oct.Arbor.Skeleton.planar_formula for the same-topology, local version.

## Every minimum on a sharp terminal set

Proofs/OctEveryMinimum.lean is the entry point for this classification.
Oct.every_reduced preserves the multiplicities of the unordered edges,
expressed using arbitrary symmetric edge costs. Oct.every_drawing ignores
zero loops. Oct.every_trace covers the ordinary closed segment trace when
there are no self loops. Oct.every_direction applies also before pruning.
Oct.compact_sharp_iff tests sharpness on a particular compact connected
set using one-dimensional Hausdorff measure for the octagonal distance.

The key connection is Oct.Unfold.full_rule. The drawing selected in the
plane retains the same vertices and edges after cutting open the disk.
Oct.Unfold.orient reorders the edges for this construction only.
Oct.Unfold.grow chooses and preserves a lift of every junction, and
Oct.Unfold.carry places the original abstract tree in the resulting
mesh. Oct.Unfold.place invokes the collision barrier and the six-site
rigidity theorem. Oct.Unfold.one_block rescales all rods back to the
original plane. Splitting at interior marked sites and applying the
secondary cost comparison now gives the classification of all finite
minima, without any hypothesis on which secondary minimizer was chosen.

The continuum proof uses the finite family Oct.Direct.candidates.
For a compact minimum C, adjoining an arbitrary finite subset of C to
the terminals preserves the minimum. Restricting the new optimum to
the original marking brings its image into the same finite family.
A finite intersection argument captures C in one member. Proper
containment of a compact connected minimum in that member would cost
positive extra length. Distinct layouts may have the same site set.

## Arbitrary connected images

The entry theorem Oct.sharp_hausdorff_images in OctAllImages.lean uses
the minimum cost of ordinary spanning trees. It treats a given connected
set containing the terminals, with one-dimensional Hausdorff measure
in the octagonal metric. There is no compactness or measurability premise.
Exact equality holds precisely for the segment trace of a layout.

Oct.Direct.connected_capture puts a given connected minimum in a member
of the finite family, even if the competitor is not known to be closed.
In a standard trace every point is indispensable for connecting the
terminals. Splitting a rod at a missing point and cutting a resulting
positive bridge would separate the competitor by two closed sets.
See Oct.Direct.CutImage.trace_forced and Oct.Direct.StandardImage.required.
Hence the candidate coincides with the competitor. Compactness follows.
The finiteness assertion counts distinct images, ignoring any repeated
descriptions. It does not require a bijection with incidence lists.

## Counting images

In OctImageDecomposition.lean, Oct.Images.bijection identifies the
minimizing connected images on a fixed sharp set with the admissible
families of six-point sets. The labels inside a block and its order
of insertion are forgotten. A single six-point set fixes its tree
up to the half turn, which preserves its trace. In the reverse
direction a connected six-site minimum cannot meet both sides of
a marked split away from the joint. Otherwise the two smaller sets
at the cut would both attain equality and have at least six sites
each. The formal argument also applies to closed connected pieces.
Oct.Images.upper bounds the number of images on m sites by
the binomial coefficient choose(8m,(m-1)/5).

## Build

Use Lean 4.37.1, Python 3.10 or later and the mathlib release pinned in
lakefile.toml. From this directory run the following commands.

```
lake update
lake exe cache get
python -B -S verify.py --jobs 2 --external
```

For an already populated standalone checkout of mathlib, replace those
steps with the following command, adjusting the path.

```
python -B -S verify.py --mathlib /path/to/mathlib4 --jobs 2 --external
```

The standalone dependencies are expected in mathlib4/.lake/packages.
An alternate directory can be passed with --packages. The selected compiler
can be set with --lean or LEAN_CLI. The toolchain's bin directory should be on
PATH for the second check. When using elan shims, ensure that leanexport and
nanoda_bin are found in that toolchain. The verifier builds the local modules
only from their sources. It checks the SHA-256 manifest before compiling and
reads the axiom lists from the aggregate import. The only permitted axioms
are propext, Classical.choice and Quot.sound.

The optional --external step exports the named theorems with their dependencies
through leanexport and checks them with nanoda_bin. It also checks that each
theorem occurs in the statements printed by the second checker. To inspect these
and retain the build outputs, use --out with a new directory. The temporary
export can be large. A quick file-only check uses --hash-only.
