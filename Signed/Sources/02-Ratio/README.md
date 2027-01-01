# The Steiner ratio of the regular octagonal plane and all equality networks

The manuscript is Octagonal-Ratio.pdf and includes the interface to the Lean proof. Build main.tex with pdfLaTeX three times in this folder. The TeX output file is main.pdf. The two large-scale eight-site questions are treated separately and are not prerequisites here.

From the extracted folder run Python 3.11 or later with assertions enabled.

    python -B -S verify.py
    python -B -S proof.py
    python -B -S check.py
    python -B -S circle.py
    python -B -S row_bridge.py .
    python -B -S network_check.py
    python -B -S stability_check.py
    python -B -S drift_check.py
    python -B -S check_interface.py
    python -B -S sparse_laws.py
    python -B -S assembly_check.py
    python -B -S verify_global.py
    python -B -S five_global.py
    python -B -S spiral_check.py
    python -B -S spiral_upper_check.py
    python -B -S free_displacement.py
    python -B -S paired_geometry.py --samples
    python -B -S seven_witness.py
    python -B -S check_catalog.py seven-laws.txt
    python -B -S pressure_dimension.py seven-laws.txt
    python -B -S recovery_check.py
    python -B -S grid_recovery_check.py
    python -B -S local_envelope.py

The first command checks the manifest. The next three independently implement the same unit-diagram conditions. They report 398 rows, meeting the final conditions only in two ways, which recover the six-site model with equal arm sets. Row indices, orientation flags, interval representations and anchors differ. The row comparison checks 398 records, 2,260 ear readings and the correspondence of the two final models. The optional second argument of row_bridge.py expects an earlier, separate unit-diagram archive. Omit it for this edition. The current formal proof is in the sibling Lean folder. The network check tests finite parts of the multiplicity proof. The periodic argument in Section 7 handles arbitrary k.

The stability and drift scripts check the contact geometry, sharp constants, a 36-site degeneration, the one-block certificate and the formulas on a range of two-part chains. The interface script tests local directions, projected marks and pressures in both frames. The sparse-law and assembly checks separately enumerate the four labelled probability laws of smallest support and solve the full eleven-site pressure example, checking the printed affine table and two proofs of feasibility. The independent audit verify_global.py uses a projection onto a quotient to reduce the one-block problem to 98 five-element subsets, checks incidence and the two-block identities and verifies the seven-tree witness. The next four checkers handle unrestricted five-tree laws for eleven sites, the shrinking spiral, the matching upper estimate and the doubled chain including the tests on 11, 26 and 31 sites. The doubled-chain tests include 1,377 affine comparisons for the sharp radii. The alternative integer implementation checks them and tests selected lengths by elimination and spanning trees. The regression checks on finite lengths supplement the proofs that treat all lengths.

The witness and catalogue scripts validate a seven-tree witness and each of the 16,116 labelled supports, checking contact weights and balance. Each line of seven-laws.txt gives x, y and seven masses, as a:b:d for (a + b sqrt(2))/d, then seven hexadecimal tree masks in mass order. From the low bit the edges are the nine columns of the first block in the pressure table, then those of the second, then 47 and 06. Divide the masses by alpha to obtain probabilities.

The pressure projection script compares supports, tests the ranks for the exceptional cases and checks the three distributions whose convex hull maps to the triangle of area 1/100. The recovery checks cover 64 frames, margins for matching blocks, all four local extremizers and examples of induced grid trees. The independent displacement calculation enumerates 1,010 feasible vertices in 64 shared-site patterns. At first attainment of the four nontrivial local constants, the respective numbers of relative orientations with incidences, excluding scale data, are 1, 6, 1 and 1. The shifted-grid check verifies the variation table, the coefficient comparison and selected rounding examples. The manuscript proves max(k/44, k/30 - 17/20) < K_k^= <= K_k <= min(424 k, (1365 + 165 k)/2). See the section on recovery from short and long components and the formal entry points below. The support projection argument uses completeness of the seven-tree list.

For the exclusions and completeness argument, use GNU C++17 with __int128. Set CXX to a compiler path if needed. The first command below creates and removes its own temporary files. To regenerate the catalogue, append --catalog new-list.txt with an unused filename. For the exclusion through six atoms and one witness only, append --minimum-only instead.

    python -B -S verify_support.py
    python -B -S verify_corners.py
    python -B -S pressure_selector.py
    python -B -S affine_origin.py

The second command verifies the two twelve-tree constructions, both upper vertices and the obstructions for ten trees or a fixed list of eleven. Use --tables-only for a short standard-library check of the constructions. See SUPPORT.md for reproduction with a regenerated catalogue.

The third command checks the continuous, smooth and affine laws and the two-list calculation in the specified column span. To evaluate both continuous endpoint choices, the smooth choice and the affine choice at x = 1/20 and y = 1/10, run

    python -B -S pressure_selector.py 1/20 1/10

Use a:b:d for (a + b sqrt(2))/d. The output gives a hexadecimal edge mask in catalogue order and the mass for each tree used. The masses sum to alpha. The formulas include the smooth rational choice with one affine denominator. The continuous, differentiable and polynomial bounds all allow arbitrary labelled trees. The characterization of two particular lists uses the stated column space.

The second command also calls affine_reduction.py and polynomial_all.py on the Y list it has just generated. The latter tests the obstruction to real analytic extension and hence to polynomial masses of any degree. The command affine_origin.py checks the origin obstruction independently of the catalogue. These tests use integer row operations, exact rational coefficients and the modular span tests justified in the paper.

The graph filters are necessary tests. The final backtracking over 14,184 trees verifies sufficiency. The catalogue alone does not rule out omitted supports. The global inequality, equality classification and stability results are independent of this separate enumeration.

## Current formal proof and recovery checks

The sibling Lean folder contains the full source closure of the stated
formal results, with 1,431 modules including the aggregate and 627 named
targets. See its README and Proofs/Aggregate.lean. The formal scope is
identified by statement in the article. It includes the geometric reduction,
the sharp inequality, equality for arbitrary connected competitors, the
bijection on minimizing images and the one-block recovery constant. It does
not certify every lemma in this source folder or the later counting papers.

Run the following from single with Python 3.11 or later.

    python -B -E -S -s check_one.py
    python -B -E -S -s check_profile.py
    python -B -E -S -s check_corners.py

These use rational arithmetic in the quadratic field. They check the sharp
constant 9/5 - sqrt(2)/2, all 24 directed orientation and site pairs, and
the corner-only exception. No optimization software is required. The
corresponding formal statements include Oct.One.Darts.sharp_rates,
Oct.One.Darts.sharp_probes, Oct.One.Darts.match_eleven and Oct.One.Darts.missing.
For scientific use, check the formal hypotheses against the intended model.
