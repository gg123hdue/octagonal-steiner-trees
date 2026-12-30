# The finite unit-disk exhaustion in Lean

Run from an extracted copy, with Lean 4.37.1 and Python 3.11+ in PATH.

    python -B -S verify.py
    python -B -S circle.py
    python -B -S drive.py --jobs 3

To regenerate the proposed finite tables from scratch, run the following in another extracted copy.

    python -B -S drive.py --jobs 3 --regenerate
    python -B -S verify.py

The second manifest check should match all source files byte for byte. The Lean build creates .olean and .txt files locally. Set LEAN_CLI to a specific lean or lean.exe if necessary. No Lake dependencies or mathlib are used. The jobs option controls parallel processes, each using one Lean thread. All builds recompile all sources in dependency order. No object files are distributed. The generator is optional. A direct run needs only Python's standard library as the driver and the stock Lean distribution to compile the included .lean files.

## Claim

Start with Diagram.lean and the statement of Disk.six_or_strict. Work over an arbitrary linearly ordered commutative ring, r*r=2, 0≤r. For each recursively admissible Diagram, either the cost is strictly above (number of leaves minus one) times 28+4r or it is equal, with six leaves, shape s=1, one of two orientation modes, and all six sites and all nine geometric segments of the normalized model. IsModel in Model.lean compares coordinate pairs, allowing reversal of an edge. The positions are scaled by 40 on input and by 80 after applying twice a compass isometry and a translation. Disk.both_examples supplies explicit equality examples for these two modes at t=3r-4. Both main statements report only propext, Classical.choice and Quot.sound.

The proof addresses the finite step in the accompanying Octagonal-Ratio paper. It proves an unbounded inductive statement with finite certificates. No geometric reduction or equivalence between an arbitrary disk and the recursive input is taken as a Lean axiom. Those steps remain outside this formalization. In particular the rank argument, sector geometry, pressure bound, existence of a suitable cut and equality decomposition need mathematical review. No claim is made of a Lean proof for arbitrary networks in the plane.

## Reading guide

* Bounds, Sign and Warrant implement affine forms and algebraic conflict witnesses. Invalid atom indices give a weak zero inequality. The checker proves every excluded conjunction impossible and every claimed interval endpoint valid from its hypotheses.
* Lattice, Ears, Linking and Measured specify directed components, exact branch tests, the unbounded inductive reachability relation and the independent sum of arm lengths. In mode K use k=K mod 4 with s=0 for K<4, otherwise 0<s≤1. The same parameters s,t must work throughout. Leaf bounds are spelled out in seedCell.
* Components are anchored at the first leaf. Children occur in cyclic order. A left child with last index a has reflected last index −a after merging. Insert the second copy at d−a for each of six choices d. In a final join instead use a+d and reflect only the second child. This convention differs from the first implementation in the paper.
* Complete turns are distributed over both ends of every boundary gap in readings. The rightmost ear is tested first. An inexact proposed pressure quotient gives no more constraints in that branch. This makes the test weaker and cannot prove a spurious exclusion. The last stored segment of a pressure sum records the number of removed leaves. It is used for both interval capacity bounds.
* Thin proves the first screening covers every possible pair. Certificate covers all six moves in every surviving pair, including all turn distributions. Linking combines the two by induction, with no word-size or leaf-count hypothesis. Finish treats the final edge. Classification combines eight finite proofs. Sharp relates the final check to the independent cost by induction. Realization and Model recover the two witnesses and full drawings.
* Rows, Cut, Covered, Ear, Done and Final are the generated modules. All decisions that discharge a closed case use ordinary kernel reduction. Creating hypotheses in Python does not change the theorem being proved. Records produced by the generator are hints for the proof. The search is not a trusted part of the build.
* The input and output functions and their mathematical interpretation remain the primary places for independent review. A source audit and a passing kernel check have different scopes.

Prepared locally with AI assistance. No peer review or registry validation is asserted.
