# Formal proof index for Paper 02

The source links open the Lean declarations. Each row also links to the
types printed by Lean and by the independent kernel. The underscore below
a theorem in the raw kernel listing omits the proof term for display.
The checker reads that term from the [export](Kernel/proof.ndjson.xz).

**A note on bound variables.** In the raw kernel output, different
variables can share a printed name. For example, the
[fixed-order statement](Kernel/statements.txt#L1371) prints both the order
and the positive witness as `n`. The [Lean source](Lean/Proofs/OctFiniteClassification.lean#L31)
uses $n$ for the order and $k$ for the witness in $n=5k+1$. In the
exported expression the left side is the outer variable at index 2.
The witness on the right is at index 0. These indices count binders
outward from the occurrence, including the proof of the size bound.
The [binding check](check_binders.py) verifies the expression structure
for `Oct.fixed_attainment`, `Oct.fixed_nonattainment` and
`Oct.fixed_tree_minimum`. Use the source links to read definitions and
hypotheses. Both displays may suppress implicit arguments.

See the [signed manuscript](02-Octagonal-Ratio.pdf), the
[build instructions](Lean/README.md) and the [verification record](Kernel/report.json).
The unit-diagram pressure results are collected [separately](Lean-Unit-Diagrams/README.md).

## Reading guide

| Question | Lean source | Type displays |
| --- | --- | --- |
| The sharp ratio as a least value | [`Oct.sharp`](Lean/Proofs/OctConstant.lean#L42) | [Lean](Kernel/lean-types.txt#L1) · [Kernel](Kernel/statements.txt#L1) |
| Maximum relative saving | [`Oct.max_saving`](Lean/Proofs/OctConstant.lean#L52) | [Lean](Kernel/lean-types.txt#L6) · [Kernel](Kernel/statements.txt#L21) |
| Six terminals attaining the bound | [`Oct.six`](Lean/Proofs/OctConstant.lean#L36) | [Lean](Kernel/lean-types.txt#L9) · [Kernel](Kernel/statements.txt#L34) |
| Ordinary finite-tree costs | [`Oct.Lattice.finite_sharp`](Lean/Proofs/OctLatticePaper.lean#L27) | [Lean](Kernel/lean-types.txt#L93) · [Kernel](Kernel/statements.txt#L280) |
| Marked disks | [`Oct.marked_disk`](Lean/Proofs/OctConstant.lean#L22) | [Lean](Kernel/lean-types.txt#L17) · [Kernel](Kernel/statements.txt#L56) |
| The first limiting argument | [`Oct.Arbor.Passage.weak`](Lean/Proofs/OctWeak.lean#L45) | [Lean](Kernel/lean-types.txt#L31) · [Kernel](Kernel/statements.txt#L116) |
| Regularity of the limit | [`Oct.Bridge.Rooted.Limit.regular`](Lean/Proofs/BridgeRegular.lean#L40) | [Lean](Kernel/lean-types.txt#L69) · [Kernel](Kernel/statements.txt#L219) |
| The equality test for a unit diagram | [`Oct.Bridge.Rooted.Source.six_or_strict`](Lean/Proofs/BridgeVerdict.lean#L31) | [Lean](Kernel/lean-types.txt#L64) · [Kernel](Kernel/statements.txt#L206) |
| Finite equality and recursive gluing | [`Oct.finite_equality`](Lean/Proofs/OctEquality.lean#L31) | [Lean](Kernel/lean-types.txt#L393) · [Kernel](Kernel/statements.txt#L1055) |
| Incidence and path criterion | [`Oct.finite_incidence`](Lean/Proofs/OctFiniteClassification.lean#L40) | [Lean](Kernel/lean-types.txt#L493) · [Kernel](Kernel/statements.txt#L1379) |
| Attainable cardinalities | [`Oct.sizes`](Lean/Proofs/OctEquality.lean#L42) | [Lean](Kernel/lean-types.txt#L398) · [Kernel](Kernel/statements.txt#L1075) |
| Attainable MST edge multisets | [`Oct.spectrum`](Lean/Proofs/OctEquality.lean#L38) | [Lean](Kernel/lean-types.txt#L396) · [Kernel](Kernel/statements.txt#L1068) |
| Infimum at a fixed order $n \ge 6$ | [`Oct.fixed_tree_infimum`](Lean/Proofs/OctFiniteClassification.lean#L26) | [Lean](Kernel/lean-types.txt#L491) · [Kernel](Kernel/statements.txt#L1365) |
| Attainment at a fixed order $n \ge 6$ | [`Oct.fixed_tree_minimum`](Lean/Proofs/OctFiniteClassification.lean#L31) | [Lean](Kernel/lean-types.txt#L492) · [Kernel](Kernel/statements.txt#L1371) |
| Secondary minimization and signed frames | [`Oct.Direct.secondary_selection`](Lean/Proofs/OctDirectSelection.lean#L29) | [Lean](Kernel/lean-types.txt#L824) · [Kernel](Kernel/statements.txt#L2168) |
| Reduced finite minimizers at equality | [`Oct.every_reduced`](Lean/Proofs/OctEveryMinimum.lean#L18) | [Lean](Kernel/lean-types.txt#L1009) · [Kernel](Kernel/statements.txt#L2618) |
| Images of all finite minimizers at equality | [`Oct.every_drawing`](Lean/Proofs/OctEveryMinimum.lean#L32) | [Lean](Kernel/lean-types.txt#L1018) · [Kernel](Kernel/statements.txt#L2641) |
| Connected competitors and Hausdorff measure | [`Oct.sharp_hausdorff_images`](Lean/Proofs/OctAllImages.lean#L43) | [Lean](Kernel/lean-types.txt#L1081) · [Kernel](Kernel/statements.txt#L2799) |
| Minimizing images and block families | [`Oct.Images.bijection`](Lean/Proofs/OctImageDecomposition.lean#L52) | [Lean](Kernel/lean-types.txt#L1124) · [Kernel](Kernel/statements.txt#L2910) |
| Recovering terminals from an unmarked image | [`Oct.Recover.unmarked_iff`](Lean/Proofs/OctRecoverTerminals.lean#L44) | [Lean](Kernel/lean-types.txt#L1247) · [Kernel](Kernel/statements.txt#L3248) |
| Local recovery at a fixed block count | [`Oct.LocalBound.fixed_local_least`](Lean/Proofs/OctFixedRecovery.lean#L55) | [Lean](Kernel/lean-types.txt#L2098) · [Kernel](Kernel/statements.txt#L5245) |
| Global linear bounds | [`Oct.LocalBound.probe_rate`](Lean/Proofs/OctEfficientRate.lean#L32) | [Lean](Kernel/lean-types.txt#L2425) · [Kernel](Kernel/statements.txt#L6118) |
| One-block recovery constant | [`Oct.One.exact_one`](Lean/Proofs/OctSoloOptimal.lean#L48) | [Lean](Kernel/lean-types.txt#L2724) · [Kernel](Kernel/statements.txt#L6871) |
| Equality for a single block | [`Oct.One.equivalent`](Lean/Proofs/OctSoloFinal.lean#L63) | [Lean](Kernel/lean-types.txt#L2735) · [Kernel](Kernel/statements.txt#L6902) |
| Directional constants | [`Oct.One.Darts.sharp_rates`](Lean/Proofs/OctDartsSharp.lean#L57) | [Lean](Kernel/lean-types.txt#L2806) · [Kernel](Kernel/statements.txt#L7101) |
| The omitted-site test | [`Oct.One.Darts.missing`](Lean/Proofs/OctDartsOmitted.lean#L57) | [Lean](Kernel/lean-types.txt#L2801) · [Kernel](Kernel/statements.txt#L7086) |
| Equality parameters in the exceptional cases | [`Oct.One.Darts.unique_at`](Lean/Proofs/OctDartsFinal.lean#L55) | [Lean](Kernel/lean-types.txt#L2824) · [Kernel](Kernel/statements.txt#L7148) |

## All 627 targets

The order is that of [Aggregate.lean](Lean/Proofs/Aggregate.lean).
The final column points to each declaration's axiom list as reported by Lean.
The full definitions and hypotheses are in the linked sources.


### Targets 1 to 100

| No. | Lean source | Type displays | Lean dependencies |
| ---: | --- | --- | --- |
| 1 | [`Oct.sharp`](Lean/Proofs/OctConstant.lean#L42) | [Lean](Kernel/lean-types.txt#L1) · [Kernel](Kernel/statements.txt#L1) | [Axioms](Kernel/axioms.txt#L1) |
| 2 | [`Oct.greatest`](Lean/Proofs/OctConstant.lean#L47) | [Lean](Kernel/lean-types.txt#L3) · [Kernel](Kernel/statements.txt#L12) | [Axioms](Kernel/axioms.txt#L2) |
| 3 | [`Oct.max_saving`](Lean/Proofs/OctConstant.lean#L52) | [Lean](Kernel/lean-types.txt#L6) · [Kernel](Kernel/statements.txt#L21) | [Axioms](Kernel/axioms.txt#L3) |
| 4 | [`Oct.six`](Lean/Proofs/OctConstant.lean#L36) | [Lean](Kernel/lean-types.txt#L9) · [Kernel](Kernel/statements.txt#L34) | [Axioms](Kernel/axioms.txt#L4) |
| 5 | [`Oct.plane`](Lean/Proofs/OctConstant.lean#L31) | [Lean](Kernel/lean-types.txt#L13) · [Kernel](Kernel/statements.txt#L41) | [Axioms](Kernel/axioms.txt#L5) |
| 6 | [`Oct.network`](Lean/Proofs/OctConstant.lean#L27) | [Lean](Kernel/lean-types.txt#L15) · [Kernel](Kernel/statements.txt#L49) | [Axioms](Kernel/axioms.txt#L6) |
| 7 | [`Oct.marked_disk`](Lean/Proofs/OctConstant.lean#L22) | [Lean](Kernel/lean-types.txt#L17) · [Kernel](Kernel/statements.txt#L56) | [Axioms](Kernel/axioms.txt#L7) |
| 8 | [`Oct.no_obstruction`](Lean/Proofs/OctConstant.lean#L18) | [Lean](Kernel/lean-types.txt#L20) · [Kernel](Kernel/statements.txt#L65) | [Axioms](Kernel/axioms.txt#L8) |
| 9 | [`Oct.arms`](Lean/Proofs/OctConstant.lean#L14) | [Lean](Kernel/lean-types.txt#L21) · [Kernel](Kernel/statements.txt#L67) | [Axioms](Kernel/axioms.txt#L9) |
| 10 | [`Oct.Extremal.obstruction`](Lean/Proofs/OctInstalled.lean#L52) | [Lean](Kernel/lean-types.txt#L22) · [Kernel](Kernel/statements.txt#L69) | [Axioms](Kernel/axioms.txt#L10) |
| 11 | [`Oct.Extremal.Apex.three`](Lean/Proofs/OctThree.lean#L43) | [Lean](Kernel/lean-types.txt#L26) · [Kernel](Kernel/statements.txt#L93) | [Axioms](Kernel/axioms.txt#L11) |
| 12 | [`Oct.Extremal.Sequence.apex`](Lean/Proofs/OctApex.lean#L66) | [Lean](Kernel/lean-types.txt#L29) · [Kernel](Kernel/statements.txt#L100) | [Axioms](Kernel/axioms.txt#L12) |
| 13 | [`Oct.Arbor.Passage.weak`](Lean/Proofs/OctWeak.lean#L45) | [Lean](Kernel/lean-types.txt#L31) · [Kernel](Kernel/statements.txt#L116) | [Axioms](Kernel/axioms.txt#L13) |
| 14 | [`Oct.Arbor.Skeleton.limiting`](Lean/Proofs/OctTint.lean#L64) | [Lean](Kernel/lean-types.txt#L40) · [Kernel](Kernel/statements.txt#L143) | [Axioms](Kernel/axioms.txt#L14) |
| 15 | [`Oct.Motion.Layout.drawing_limit`](Lean/Proofs/MotionLimit.lean#L51) | [Lean](Kernel/lean-types.txt#L46) · [Kernel](Kernel/statements.txt#L163) | [Axioms](Kernel/axioms.txt#L15) |
| 16 | [`Oct.Bridge.Rooted.Source.six_or_strict`](Lean/Proofs/BridgeVerdict.lean#L31) | [Lean](Kernel/lean-types.txt#L64) · [Kernel](Kernel/statements.txt#L206) | [Axioms](Kernel/axioms.txt#L16) |
| 17 | [`Oct.Bridge.Rooted.Limit.regular`](Lean/Proofs/BridgeRegular.lean#L40) | [Lean](Kernel/lean-types.txt#L69) · [Kernel](Kernel/statements.txt#L219) | [Axioms](Kernel/axioms.txt#L17) |
| 18 | [`Oct.Motion.PlaneLift.classical_plane`](Lean/Proofs/MotionConclusion.lean#L31) | [Lean](Kernel/lean-types.txt#L77) · [Kernel](Kernel/statements.txt#L239) | [Axioms](Kernel/axioms.txt#L18) |
| 19 | [`Oct.Motion.PlaneLift.terminal_minimum`](Lean/Proofs/MotionTerminals.lean#L31) | [Lean](Kernel/lean-types.txt#L79) · [Kernel](Kernel/statements.txt#L248) | [Axioms](Kernel/axioms.txt#L19) |
| 20 | [`Oct.Motion.PlaneLift.witness`](Lean/Proofs/MotionSharp.lean#L32) | [Lean](Kernel/lean-types.txt#L81) · [Kernel](Kernel/statements.txt#L252) | [Axioms](Kernel/axioms.txt#L20) |
| 21 | [`Oct.Lattice.finite_trees`](Lean/Proofs/OctLatticePaper.lean#L19) | [Lean](Kernel/lean-types.txt#L89) · [Kernel](Kernel/statements.txt#L265) | [Axioms](Kernel/axioms.txt#L21) |
| 22 | [`Oct.Lattice.finite_sharp`](Lean/Proofs/OctLatticePaper.lean#L27) | [Lean](Kernel/lean-types.txt#L93) · [Kernel](Kernel/statements.txt#L280) | [Axioms](Kernel/axioms.txt#L22) |
| 23 | [`Oct.Lattice.finite_six`](Lean/Proofs/OctLatticePaper.lean#L40) | [Lean](Kernel/lean-types.txt#L102) · [Kernel](Kernel/statements.txt#L301) | [Axioms](Kernel/axioms.txt#L23) |
| 24 | [`Oct.Lattice.plane_attains`](Lean/Proofs/OctLatticeMinimum.lean#L26) | [Lean](Kernel/lean-types.txt#L106) · [Kernel](Kernel/statements.txt#L311) | [Axioms](Kernel/axioms.txt#L24) |
| 25 | [`Oct.Lattice.plane_minimum`](Lean/Proofs/OctLatticeMinimum.lean#L43) | [Lean](Kernel/lean-types.txt#L108) · [Kernel](Kernel/statements.txt#L319) | [Axioms](Kernel/axioms.txt#L25) |
| 26 | [`Oct.Margin.five`](Lean/Proofs/OctSeparation.lean#L86) | [Lean](Kernel/lean-types.txt#L109) · [Kernel](Kernel/statements.txt#L323) | [Axioms](Kernel/axioms.txt#L26) |
| 27 | [`Oct.Margin.First.six`](Lean/Proofs/OctSeparation.lean#L81) | [Lean](Kernel/lean-types.txt#L110) · [Kernel](Kernel/statements.txt#L325) | [Axioms](Kernel/axioms.txt#L27) |
| 28 | [`Oct.Margin.gap_iff`](Lean/Proofs/OctFirstSix.lean#L90) | [Lean](Kernel/lean-types.txt#L111) · [Kernel](Kernel/statements.txt#L327) | [Axioms](Kernel/axioms.txt#L28) |
| 29 | [`Oct.Margin.uniform_five`](Lean/Proofs/OctFirstSix.lean#L69) | [Lean](Kernel/lean-types.txt#L112) · [Kernel](Kernel/statements.txt#L329) | [Axioms](Kernel/axioms.txt#L29) |
| 30 | [`Oct.Margin.strict`](Lean/Proofs/OctFirstSix.lean#L74) | [Lean](Kernel/lean-types.txt#L116) · [Kernel](Kernel/statements.txt#L338) | [Axioms](Kernel/axioms.txt#L30) |
| 31 | [`Oct.Margin.first_six`](Lean/Proofs/OctFirstSix.lean#L79) | [Lean](Kernel/lean-types.txt#L118) · [Kernel](Kernel/statements.txt#L344) | [Axioms](Kernel/axioms.txt#L31) |
| 32 | [`Oct.Margin.finite_first_six`](Lean/Proofs/OctFirstSix.lean#L104) | [Lean](Kernel/lean-types.txt#L123) · [Kernel](Kernel/statements.txt#L357) | [Axioms](Kernel/axioms.txt#L32) |
| 33 | [`Oct.FixedType.tidy_of_small`](Lean/Proofs/OctGaugeUnit.lean#L35) | [Lean](Kernel/lean-types.txt#L133) · [Kernel](Kernel/statements.txt#L380) | [Axioms](Kernel/axioms.txt#L33) |
| 34 | [`Oct.FixedType.improve`](Lean/Proofs/OctGaugeUnit.lean#L95) | [Lean](Kernel/lean-types.txt#L135) · [Kernel](Kernel/statements.txt#L386) | [Axioms](Kernel/axioms.txt#L34) |
| 35 | [`Oct.FixedType.equal_levels`](Lean/Proofs/OctCommon.lean#L19) | [Lean](Kernel/lean-types.txt#L142) · [Kernel](Kernel/statements.txt#L407) | [Axioms](Kernel/axioms.txt#L35) |
| 36 | [`Oct.FixedType.fixed_six`](Lean/Proofs/OctFixedSix.lean#L22) | [Lean](Kernel/lean-types.txt#L148) · [Kernel](Kernel/statements.txt#L423) | [Axioms](Kernel/axioms.txt#L36) |
| 37 | [`Oct.FixedType.exact_contact`](Lean/Proofs/OctContactSix.lean#L29) | [Lean](Kernel/lean-types.txt#L160) · [Kernel](Kernel/statements.txt#L448) | [Axioms](Kernel/axioms.txt#L37) |
| 38 | [`Oct.FixedType.signed_six`](Lean/Proofs/OctSignedSix.lean#L44) | [Lean](Kernel/lean-types.txt#L167) · [Kernel](Kernel/statements.txt#L465) | [Axioms](Kernel/axioms.txt#L38) |
| 39 | [`Oct.FixedType.signed_to_disk`](Lean/Proofs/OctSignedDisk.lean#L15) | [Lean](Kernel/lean-types.txt#L168) · [Kernel](Kernel/statements.txt#L467) | [Axioms](Kernel/axioms.txt#L39) |
| 40 | [`Oct.Marked.intake`](Lean/Proofs/MarkedIntake.lean#L14) | [Lean](Kernel/lean-types.txt#L173) · [Kernel](Kernel/statements.txt#L476) | [Axioms](Kernel/axioms.txt#L40) |
| 41 | [`Oct.Lattice.Assembly.first_classification`](Lean/Proofs/OctSiteSix.lean#L27) | [Lean](Kernel/lean-types.txt#L195) · [Kernel](Kernel/statements.txt#L544) | [Axioms](Kernel/axioms.txt#L41) |
| 42 | [`Oct.Lattice.Assembly.finite_first_classification`](Lean/Proofs/OctSiteSix.lean#L36) | [Lean](Kernel/lean-types.txt#L197) · [Kernel](Kernel/statements.txt#L550) | [Axioms](Kernel/axioms.txt#L42) |
| 43 | [`Oct.Motion.Layout.intrinsic_bonus`](Lean/Proofs/MotionIntrinsicBonus.lean#L28) | [Lean](Kernel/lean-types.txt#L200) · [Kernel](Kernel/statements.txt#L561) | [Axioms](Kernel/axioms.txt#L43) |
| 44 | [`Oct.Lattice.Assembly.Atomic.characterization`](Lean/Proofs/OctLatticeCriterion.lean#L74) | [Lean](Kernel/lean-types.txt#L204) · [Kernel](Kernel/statements.txt#L573) | [Axioms](Kernel/axioms.txt#L44) |
| 45 | [`Oct.Lattice.Assembly.Atomic.spectrum_iff`](Lean/Proofs/OctLatticeClassification.lean#L115) | [Lean](Kernel/lean-types.txt#L206) · [Kernel](Kernel/statements.txt#L579) | [Axioms](Kernel/axioms.txt#L45) |
| 46 | [`Oct.Lattice.Assembly.Atomic.sizes_iff`](Lean/Proofs/OctLatticeClassification.lean#L93) | [Lean](Kernel/lean-types.txt#L208) · [Kernel](Kernel/statements.txt#L583) | [Axioms](Kernel/axioms.txt#L46) |
| 47 | [`Oct.Lattice.Assembly.Permitted.occurs`](Lean/Proofs/OctLatticeClassification.lean#L110) | [Lean](Kernel/lean-types.txt#L210) · [Kernel](Kernel/statements.txt#L593) | [Axioms](Kernel/axioms.txt#L47) |
| 48 | [`Oct.Lattice.Assembly.Built.sufficient`](Lean/Proofs/OctLatticeLayout.lean#L126) | [Lean](Kernel/lean-types.txt#L212) · [Kernel](Kernel/statements.txt#L597) | [Axioms](Kernel/axioms.txt#L48) |
| 49 | [`Oct.Marked.proper_final`](Lean/Proofs/MarkedProper.lean#L14) | [Lean](Kernel/lean-types.txt#L214) · [Kernel](Kernel/statements.txt#L601) | [Axioms](Kernel/axioms.txt#L49) |
| 50 | [`Oct.Marked.Separate.freeze`](Lean/Proofs/MarkedProper.lean#L31) | [Lean](Kernel/lean-types.txt#L228) · [Kernel](Kernel/statements.txt#L645) | [Axioms](Kernel/axioms.txt#L50) |
| 51 | [`Oct.Motion.Tilt.guard_compatible`](Lean/Proofs/MotionGuardCompatible.lean#L62) | [Lean](Kernel/lean-types.txt#L245) · [Kernel](Kernel/statements.txt#L699) | [Axioms](Kernel/axioms.txt#L51) |
| 52 | [`Oct.Motion.Tilt.completion_maximum_retile`](Lean/Proofs/MotionTiltCompletionRetile.lean#L21) | [Lean](Kernel/lean-types.txt#L248) · [Kernel](Kernel/statements.txt#L707) | [Axioms](Kernel/axioms.txt#L52) |
| 53 | [`Oct.Bridge.Rooted.Frozen.split_at`](Lean/Proofs/BridgeCutCluster.lean#L69) | [Lean](Kernel/lean-types.txt#L290) · [Kernel](Kernel/statements.txt#L788) | [Axioms](Kernel/axioms.txt#L53) |
| 54 | [`Oct.Bridge.Rooted.SplitAt.large`](Lean/Proofs/BridgeCutCount.lean#L44) | [Lean](Kernel/lean-types.txt#L297) · [Kernel](Kernel/statements.txt#L815) | [Axioms](Kernel/axioms.txt#L54) |
| 55 | [`Oct.Bridge.Rooted.Component.normalize`](Lean/Proofs/BridgeCutScale.lean#L60) | [Lean](Kernel/lean-types.txt#L302) · [Kernel](Kernel/statements.txt#L826) | [Axioms](Kernel/axioms.txt#L55) |
| 56 | [`Oct.FixedType.Barrier.through_ten`](Lean/Proofs/OctGuardStop.lean#L23) | [Lean](Kernel/lean-types.txt#L308) · [Kernel](Kernel/statements.txt#L840) | [Axioms](Kernel/axioms.txt#L56) |
| 57 | [`Oct.FixedType.Barrier.six_info`](Lean/Proofs/OctSixInfo.lean#L33) | [Lean](Kernel/lean-types.txt#L309) · [Kernel](Kernel/statements.txt#L844) | [Axioms](Kernel/axioms.txt#L57) |
| 58 | [`Oct.FixedType.Barrier.signed_through_ten`](Lean/Proofs/OctGuardLimit.lean#L34) | [Lean](Kernel/lean-types.txt#L313) · [Kernel](Kernel/statements.txt#L856) | [Axioms](Kernel/axioms.txt#L58) |
| 59 | [`Oct.FixedType.Barrier.ban`](Lean/Proofs/OctGuardBan.lean#L39) | [Lean](Kernel/lean-types.txt#L314) · [Kernel](Kernel/statements.txt#L860) | [Axioms](Kernel/axioms.txt#L59) |
| 60 | [`Oct.Lattice.Assembly.through_ten`](Lean/Proofs/OctTen.lean#L15) | [Lean](Kernel/lean-types.txt#L318) · [Kernel](Kernel/statements.txt#L872) | [Axioms](Kernel/axioms.txt#L60) |
| 61 | [`Oct.Lattice.Assembly.strict_seven_to_ten`](Lean/Proofs/OctTen.lean#L20) | [Lean](Kernel/lean-types.txt#L320) · [Kernel](Kernel/statements.txt#L878) | [Axioms](Kernel/axioms.txt#L61) |
| 62 | [`Oct.Lattice.Assembly.finite_through_ten`](Lean/Proofs/OctTen.lean#L29) | [Lean](Kernel/lean-types.txt#L322) · [Kernel](Kernel/statements.txt#L885) | [Axioms](Kernel/axioms.txt#L62) |
| 63 | [`Oct.Lattice.Assembly.atomic_of_separation`](Lean/Proofs/OctTen.lean#L37) | [Lean](Kernel/lean-types.txt#L325) · [Kernel](Kernel/statements.txt#L896) | [Axioms](Kernel/axioms.txt#L63) |
| 64 | [`Oct.Lattice.Assembly.Sector.apex_pair`](Lean/Proofs/OctLatticeSectorSix.lean#L76) | [Lean](Kernel/lean-types.txt#L327) · [Kernel](Kernel/statements.txt#L901) | [Axioms](Kernel/axioms.txt#L64) |
| 65 | [`Oct.Lattice.Assembly.Sector.along_block`](Lean/Proofs/OctGermContact.lean#L64) | [Lean](Kernel/lean-types.txt#L341) · [Kernel](Kernel/statements.txt#L933) | [Axioms](Kernel/axioms.txt#L65) |
| 66 | [`Oct.Lattice.Germ.weak_gate`](Lean/Proofs/OctLatticeGermWeak.lean#L84) | [Lean](Kernel/lean-types.txt#L352) · [Kernel](Kernel/statements.txt#L961) | [Axioms](Kernel/axioms.txt#L66) |
| 67 | [`Oct.Motion.Spoke.positive_blocked`](Lean/Proofs/MotionSpokeGate.lean#L54) | [Lean](Kernel/lean-types.txt#L357) · [Kernel](Kernel/statements.txt#L972) | [Axioms](Kernel/axioms.txt#L67) |
| 68 | [`Oct.Bridge.Rooted.Pivot.sector`](Lean/Proofs/BridgeGuardSector.lean#L86) | [Lean](Kernel/lean-types.txt#L359) · [Kernel](Kernel/statements.txt#L979) | [Axioms](Kernel/axioms.txt#L68) |
| 69 | [`Oct.Lattice.Assembly.Sector.patch`](Lean/Proofs/OctGermPatch.lean#L33) | [Lean](Kernel/lean-types.txt#L370) · [Kernel](Kernel/statements.txt#L1001) | [Axioms](Kernel/axioms.txt#L69) |
| 70 | [`Oct.Lattice.Assembly.Sector.reject`](Lean/Proofs/OctGermContradiction.lean#L25) | [Lean](Kernel/lean-types.txt#L378) · [Kernel](Kernel/statements.txt#L1019) | [Axioms](Kernel/axioms.txt#L70) |
| 71 | [`Oct.FixedType.Barrier.Patched.rule`](Lean/Proofs/OctGermRule.lean#L25) | [Lean](Kernel/lean-types.txt#L385) · [Kernel](Kernel/statements.txt#L1035) | [Axioms](Kernel/axioms.txt#L71) |
| 72 | [`Oct.FixedType.Barrier.SectorRule.induction`](Lean/Proofs/OctSectors.lean#L46) | [Lean](Kernel/lean-types.txt#L386) · [Kernel](Kernel/statements.txt#L1037) | [Axioms](Kernel/axioms.txt#L72) |
| 73 | [`Oct.guarded_patch`](Lean/Proofs/OctEquality.lean#L15) | [Lean](Kernel/lean-types.txt#L388) · [Kernel](Kernel/statements.txt#L1041) | [Axioms](Kernel/axioms.txt#L73) |
| 74 | [`Oct.no_marked_collision`](Lean/Proofs/OctEquality.lean#L21) | [Lean](Kernel/lean-types.txt#L389) · [Kernel](Kernel/statements.txt#L1043) | [Axioms](Kernel/axioms.txt#L74) |
| 75 | [`Oct.irreducible`](Lean/Proofs/OctEquality.lean#L24) | [Lean](Kernel/lean-types.txt#L390) · [Kernel](Kernel/statements.txt#L1045) | [Axioms](Kernel/axioms.txt#L75) |
| 76 | [`Oct.equality`](Lean/Proofs/OctEquality.lean#L26) | [Lean](Kernel/lean-types.txt#L391) · [Kernel](Kernel/statements.txt#L1047) | [Axioms](Kernel/axioms.txt#L76) |
| 77 | [`Oct.finite_equality`](Lean/Proofs/OctEquality.lean#L31) | [Lean](Kernel/lean-types.txt#L393) · [Kernel](Kernel/statements.txt#L1055) | [Axioms](Kernel/axioms.txt#L77) |
| 78 | [`Oct.spectrum`](Lean/Proofs/OctEquality.lean#L38) | [Lean](Kernel/lean-types.txt#L396) · [Kernel](Kernel/statements.txt#L1068) | [Axioms](Kernel/axioms.txt#L78) |
| 79 | [`Oct.sizes`](Lean/Proofs/OctEquality.lean#L42) | [Lean](Kernel/lean-types.txt#L398) · [Kernel](Kernel/statements.txt#L1075) | [Axioms](Kernel/axioms.txt#L79) |
| 80 | [`Oct.strict_of_size`](Lean/Proofs/OctEquality.lean#L47) | [Lean](Kernel/lean-types.txt#L399) · [Kernel](Kernel/statements.txt#L1085) | [Axioms](Kernel/axioms.txt#L80) |
| 81 | [`Oct.Marked.Haus.Segments.continuum`](Lean/Proofs/MarkedHausTrace.lean#L91) | [Lean](Kernel/lean-types.txt#L401) · [Kernel](Kernel/statements.txt#L1096) | [Axioms](Kernel/axioms.txt#L81) |
| 82 | [`Oct.Marked.Haus.available`](Lean/Proofs/MarkedHausAccess.lean#L43) | [Lean](Kernel/lean-types.txt#L406) · [Kernel](Kernel/statements.txt#L1111) | [Axioms](Kernel/axioms.txt#L82) |
| 83 | [`Oct.Marked.Haus.open_bound`](Lean/Proofs/MarkedHausCover.lean#L88) | [Lean](Kernel/lean-types.txt#L409) · [Kernel](Kernel/statements.txt#L1122) | [Axioms](Kernel/axioms.txt#L83) |
| 84 | [`Oct.Marked.Haus.cover_bound`](Lean/Proofs/MarkedHausAny.lean#L15) | [Lean](Kernel/lean-types.txt#L412) · [Kernel](Kernel/statements.txt#L1135) | [Axioms](Kernel/axioms.txt#L84) |
| 85 | [`Oct.Marked.Haus.lower`](Lean/Proofs/MarkedHausLower.lean#L14) | [Lean](Kernel/lean-types.txt#L416) · [Kernel](Kernel/statements.txt#L1147) | [Axioms](Kernel/axioms.txt#L85) |
| 86 | [`Oct.Plane.segment_length`](Lean/Proofs/OctHausSegment.lean#L20) | [Lean](Kernel/lean-types.txt#L419) · [Kernel](Kernel/statements.txt#L1155) | [Axioms](Kernel/axioms.txt#L86) |
| 87 | [`Oct.compact_attains`](Lean/Proofs/OctHausMinimum.lean#L15) | [Lean](Kernel/lean-types.txt#L420) · [Kernel](Kernel/statements.txt#L1160) | [Axioms](Kernel/axioms.txt#L87) |
| 88 | [`Oct.compact_minimum`](Lean/Proofs/OctHausMinimum.lean#L25) | [Lean](Kernel/lean-types.txt#L424) · [Kernel](Kernel/statements.txt#L1170) | [Axioms](Kernel/axioms.txt#L88) |
| 89 | [`Oct.connected_minimum`](Lean/Proofs/OctHausMinimum.lean#L32) | [Lean](Kernel/lean-types.txt#L427) · [Kernel](Kernel/statements.txt#L1183) | [Axioms](Kernel/axioms.txt#L89) |
| 90 | [`Oct.continuum_bound`](Lean/Proofs/OctContinuum.lean#L24) | [Lean](Kernel/lean-types.txt#L430) · [Kernel](Kernel/statements.txt#L1195) | [Axioms](Kernel/axioms.txt#L90) |
| 91 | [`Oct.continuum_sharp`](Lean/Proofs/OctContinuum.lean#L38) | [Lean](Kernel/lean-types.txt#L432) · [Kernel](Kernel/statements.txt#L1204) | [Axioms](Kernel/axioms.txt#L91) |
| 92 | [`Oct.continuum_equality`](Lean/Proofs/OctContinuum.lean#L29) | [Lean](Kernel/lean-types.txt#L443) · [Kernel](Kernel/statements.txt#L1224) | [Axioms](Kernel/axioms.txt#L92) |
| 93 | [`Oct.Lattice.Assembly.incidence_iff`](Lean/Proofs/OctLatticeGrow.lean#L113) | [Lean](Kernel/lean-types.txt#L447) · [Kernel](Kernel/statements.txt#L1243) | [Axioms](Kernel/axioms.txt#L93) |
| 94 | [`Oct.Lattice.Assembly.Incidence.optimal`](Lean/Proofs/OctLatticeGrow.lean#L120) | [Lean](Kernel/lean-types.txt#L449) · [Kernel](Kernel/statements.txt#L1249) | [Axioms](Kernel/axioms.txt#L94) |
| 95 | [`Oct.Lattice.Assembly.Incidence.threshold`](Lean/Proofs/OctLatticePaths.lean#L65) | [Lean](Kernel/lean-types.txt#L453) · [Kernel](Kernel/statements.txt#L1256) | [Axioms](Kernel/axioms.txt#L95) |
| 96 | [`Oct.Lattice.Assembly.Incidence.nodup`](Lean/Proofs/OctLatticePaths.lean#L71) | [Lean](Kernel/lean-types.txt#L456) · [Kernel](Kernel/statements.txt#L1262) | [Axioms](Kernel/axioms.txt#L96) |
| 97 | [`Oct.Lattice.Assembly.Incidence.mst`](Lean/Proofs/OctLatticePaths.lean#L75) | [Lean](Kernel/lean-types.txt#L458) · [Kernel](Kernel/statements.txt#L1267) | [Axioms](Kernel/axioms.txt#L97) |
| 98 | [`Oct.incident`](Lean/Proofs/OctContinuum.lean#L15) | [Lean](Kernel/lean-types.txt#L462) · [Kernel](Kernel/statements.txt#L1275) | [Axioms](Kernel/axioms.txt#L98) |
| 99 | [`Oct.Density.fresh`](Lean/Proofs/OctFill.lean#L16) | [Lean](Kernel/lean-types.txt#L465) · [Kernel](Kernel/statements.txt#L1283) | [Axioms](Kernel/axioms.txt#L99) |
| 100 | [`Oct.Density.fill`](Lean/Proofs/OctFill.lean#L28) | [Lean](Kernel/lean-types.txt#L467) · [Kernel](Kernel/statements.txt#L1291) | [Axioms](Kernel/axioms.txt#L100) |

### Targets 101 to 200

| No. | Lean source | Type displays | Lean dependencies |
| ---: | --- | --- | --- |
| 101 | [`Oct.Density.close`](Lean/Proofs/OctPricePadding.lean#L16) | [Lean](Kernel/lean-types.txt#L470) · [Kernel](Kernel/statements.txt#L1304) | [Axioms](Kernel/axioms.txt#L101) |
| 102 | [`Oct.Density.same`](Lean/Proofs/OctPricePadding.lean#L48) | [Lean](Kernel/lean-types.txt#L473) · [Kernel](Kernel/statements.txt#L1312) | [Axioms](Kernel/axioms.txt#L102) |
| 103 | [`Oct.Density.ratio_pad`](Lean/Proofs/OctPadding.lean#L16) | [Lean](Kernel/lean-types.txt#L476) · [Kernel](Kernel/statements.txt#L1320) | [Axioms](Kernel/axioms.txt#L103) |
| 104 | [`Oct.fixed_infimum`](Lean/Proofs/OctFixedInfimum.lean#L17) | [Lean](Kernel/lean-types.txt#L487) · [Kernel](Kernel/statements.txt#L1339) | [Axioms](Kernel/axioms.txt#L104) |
| 105 | [`Oct.fixed_attainment`](Lean/Proofs/OctFixedInfimum.lean#L36) | [Lean](Kernel/lean-types.txt#L488) · [Kernel](Kernel/statements.txt#L1345) | [Axioms](Kernel/axioms.txt#L105) |
| 106 | [`Oct.fixed_nonattainment`](Lean/Proofs/OctFixedInfimum.lean#L45) | [Lean](Kernel/lean-types.txt#L489) · [Kernel](Kernel/statements.txt#L1354) | [Axioms](Kernel/axioms.txt#L106) |
| 107 | [`Oct.treeRatiosAt_eq`](Lean/Proofs/OctFiniteClassification.lean#L18) | [Lean](Kernel/lean-types.txt#L490) · [Kernel](Kernel/statements.txt#L1363) | [Axioms](Kernel/axioms.txt#L107) |
| 108 | [`Oct.fixed_tree_infimum`](Lean/Proofs/OctFiniteClassification.lean#L26) | [Lean](Kernel/lean-types.txt#L491) · [Kernel](Kernel/statements.txt#L1365) | [Axioms](Kernel/axioms.txt#L108) |
| 109 | [`Oct.fixed_tree_minimum`](Lean/Proofs/OctFiniteClassification.lean#L31) | [Lean](Kernel/lean-types.txt#L492) · [Kernel](Kernel/statements.txt#L1371) | [Axioms](Kernel/axioms.txt#L109) |
| 110 | [`Oct.finite_incidence`](Lean/Proofs/OctFiniteClassification.lean#L40) | [Lean](Kernel/lean-types.txt#L493) · [Kernel](Kernel/statements.txt#L1379) | [Axioms](Kernel/axioms.txt#L110) |
| 111 | [`Oct.Lattice.Assembly.Incidence.contact_separation`](Lean/Proofs/OctLatticeDegreeContact.lean#L61) | [Lean](Kernel/lean-types.txt#L499) · [Kernel](Kernel/statements.txt#L1403) | [Axioms](Kernel/axioms.txt#L111) |
| 112 | [`Oct.Lattice.Assembly.Incidence.arm_gap`](Lean/Proofs/OctLatticeDegree.lean#L20) | [Lean](Kernel/lean-types.txt#L503) · [Kernel](Kernel/statements.txt#L1412) | [Axioms](Kernel/axioms.txt#L112) |
| 113 | [`Oct.Lattice.Assembly.Incidence.degree`](Lean/Proofs/OctLatticeDegree.lean#L40) | [Lean](Kernel/lean-types.txt#L507) · [Kernel](Kernel/statements.txt#L1429) | [Axioms](Kernel/axioms.txt#L113) |
| 114 | [`Oct.Lattice.Assembly.Incidence.joint_support`](Lean/Proofs/OctLatticeSupportJointFrame.lean#L132) | [Lean](Kernel/lean-types.txt#L509) · [Kernel](Kernel/statements.txt#L1439) | [Axioms](Kernel/axioms.txt#L114) |
| 115 | [`Oct.Lattice.Assembly.Incidence.zero_leaf`](Lean/Proofs/OctLatticeSupportJoint.lean#L94) | [Lean](Kernel/lean-types.txt#L513) · [Kernel](Kernel/statements.txt#L1448) | [Axioms](Kernel/axioms.txt#L115) |
| 116 | [`Oct.Lattice.Assembly.Block.inward_at`](Lean/Proofs/OctLatticeSupportJointFrame.lean#L120) | [Lean](Kernel/lean-types.txt#L519) · [Kernel](Kernel/statements.txt#L1459) | [Axioms](Kernel/axioms.txt#L116) |
| 117 | [`Oct.Lattice.Assembly.Block.Inward.actual`](Lean/Proofs/OctLatticeSupportJoint.lean#L85) | [Lean](Kernel/lean-types.txt#L521) · [Kernel](Kernel/statements.txt#L1465) | [Axioms](Kernel/axioms.txt#L117) |
| 118 | [`Oct.Lattice.Assembly.Joint.calibrated`](Lean/Proofs/OctLatticeSupportJointSeed.lean#L139) | [Lean](Kernel/lean-types.txt#L524) · [Kernel](Kernel/statements.txt#L1473) | [Axioms](Kernel/axioms.txt#L118) |
| 119 | [`Oct.Lattice.Assembly.Joint.perturbation`](Lean/Proofs/OctLatticeSupportJoint.lean#L72) | [Lean](Kernel/lean-types.txt#L529) · [Kernel](Kernel/statements.txt#L1481) | [Axioms](Kernel/axioms.txt#L119) |
| 120 | [`Oct.Lattice.Assembly.Joint.block_bound`](Lean/Proofs/OctLatticeRigidBlock.lean#L16) | [Lean](Kernel/lean-types.txt#L542) · [Kernel](Kernel/statements.txt#L1502) | [Axioms](Kernel/axioms.txt#L120) |
| 121 | [`Oct.Lattice.Assembly.Joint.rigid_block`](Lean/Proofs/OctLatticeRigidBlock.lean#L80) | [Lean](Kernel/lean-types.txt#L546) · [Kernel](Kernel/statements.txt#L1511) | [Axioms](Kernel/axioms.txt#L121) |
| 122 | [`Oct.Lattice.Assembly.Joint.rigid_junction`](Lean/Proofs/OctLatticeRigidBlock.lean#L104) | [Lean](Kernel/lean-types.txt#L551) · [Kernel](Kernel/statements.txt#L1526) | [Axioms](Kernel/axioms.txt#L122) |
| 123 | [`Oct.Lattice.Assembly.Joint.work_bound`](Lean/Proofs/OctLatticeTribute.lean#L64) | [Lean](Kernel/lean-types.txt#L557) · [Kernel](Kernel/statements.txt#L1539) | [Axioms](Kernel/axioms.txt#L123) |
| 124 | [`Oct.Lattice.Assembly.Joint.originalSum`](Lean/Proofs/OctLatticeRigidAssembly.lean#L41) | [Lean](Kernel/lean-types.txt#L561) · [Kernel](Kernel/statements.txt#L1548) | [Axioms](Kernel/axioms.txt#L124) |
| 125 | [`Oct.Lattice.Assembly.Joint.standard`](Lean/Proofs/OctLatticeRigidAssembly.lean#L51) | [Lean](Kernel/lean-types.txt#L565) · [Kernel](Kernel/statements.txt#L1556) | [Axioms](Kernel/axioms.txt#L125) |
| 126 | [`Oct.Lattice.Assembly.Joint.assembly_bound`](Lean/Proofs/OctLatticeRigidAssembly.lean#L63) | [Lean](Kernel/lean-types.txt#L569) · [Kernel](Kernel/statements.txt#L1564) | [Axioms](Kernel/axioms.txt#L126) |
| 127 | [`Oct.Lattice.Assembly.Joint.assembly_rigid`](Lean/Proofs/OctLatticeRigidAssembly.lean#L82) | [Lean](Kernel/lean-types.txt#L576) · [Kernel](Kernel/statements.txt#L1576) | [Axioms](Kernel/axioms.txt#L127) |
| 128 | [`Oct.Capture.augment`](Lean/Proofs/OctContinuumCapture.lean#L17) | [Lean](Kernel/lean-types.txt#L587) · [Kernel](Kernel/statements.txt#L1590) | [Axioms](Kernel/axioms.txt#L128) |
| 129 | [`Oct.Capture.extra_length`](Lean/Proofs/OctContinuumCapture.lean#L28) | [Lean](Kernel/lean-types.txt#L590) · [Kernel](Kernel/statements.txt#L1598) | [Axioms](Kernel/axioms.txt#L129) |
| 130 | [`Oct.Capture.strict_length`](Lean/Proofs/OctContinuumCapture.lean#L46) | [Lean](Kernel/lean-types.txt#L593) · [Kernel](Kernel/statements.txt#L1605) | [Axioms](Kernel/axioms.txt#L130) |
| 131 | [`Oct.Capture.finite_test`](Lean/Proofs/OctContinuumCapture.lean#L57) | [Lean](Kernel/lean-types.txt#L596) · [Kernel](Kernel/statements.txt#L1613) | [Axioms](Kernel/axioms.txt#L131) |
| 132 | [`Oct.Capture.finite_capture`](Lean/Proofs/OctContinuumCapture.lean#L77) | [Lean](Kernel/lean-types.txt#L597) · [Kernel](Kernel/statements.txt#L1620) | [Axioms](Kernel/axioms.txt#L132) |
| 133 | [`Oct.Capture.trace_capture`](Lean/Proofs/OctContinuumCapture.lean#L93) | [Lean](Kernel/lean-types.txt#L609) · [Kernel](Kernel/statements.txt#L1636) | [Axioms](Kernel/axioms.txt#L133) |
| 134 | [`Oct.Capture.optimal_capture`](Lean/Proofs/OctContinuumCapture.lean#L111) | [Lean](Kernel/lean-types.txt#L621) · [Kernel](Kernel/statements.txt#L1651) | [Axioms](Kernel/axioms.txt#L134) |
| 135 | [`Oct.Marked.Network.fixed_all`](Lean/Proofs/OctDirectPrune.lean#L206) | [Lean](Kernel/lean-types.txt#L630) · [Kernel](Kernel/statements.txt#L1663) | [Axioms](Kernel/axioms.txt#L135) |
| 136 | [`Oct.Marked.compact_choice`](Lean/Proofs/OctDirectChoice.lean#L35) | [Lean](Kernel/lean-types.txt#L633) · [Kernel](Kernel/statements.txt#L1673) | [Axioms](Kernel/axioms.txt#L136) |
| 137 | [`Oct.Marked.Chosen.all`](Lean/Proofs/OctDirectChoice.lean#L27) | [Lean](Kernel/lean-types.txt#L636) · [Kernel](Kernel/statements.txt#L1685) | [Axioms](Kernel/axioms.txt#L137) |
| 138 | [`Oct.Arbor.Skeleton.tree_forces`](Lean/Proofs/OctDirectMotion.lean#L79) | [Lean](Kernel/lean-types.txt#L641) · [Kernel](Kernel/statements.txt#L1693) | [Axioms](Kernel/axioms.txt#L138) |
| 139 | [`Oct.Arbor.Skeleton.compare_pair`](Lean/Proofs/OctDirectTranslate.lean#L74) | [Lean](Kernel/lean-types.txt#L650) · [Kernel](Kernel/statements.txt#L1709) | [Axioms](Kernel/axioms.txt#L139) |
| 140 | [`Oct.Arbor.Skeleton.linked_of_comparisons`](Lean/Proofs/OctDirectUniform.lean#L86) | [Lean](Kernel/lean-types.txt#L655) · [Kernel](Kernel/statements.txt#L1723) | [Axioms](Kernel/axioms.txt#L140) |
| 141 | [`Oct.Arbor.Skeleton.direct_uniform`](Lean/Proofs/OctDirectUniform.lean#L111) | [Lean](Kernel/lean-types.txt#L662) · [Kernel](Kernel/statements.txt#L1735) | [Axioms](Kernel/axioms.txt#L141) |
| 142 | [`Oct.Arbor.Skeleton.direct_orient`](Lean/Proofs/OctDirectShape.lean#L38) | [Lean](Kernel/lean-types.txt#L669) · [Kernel](Kernel/statements.txt#L1755) | [Axioms](Kernel/axioms.txt#L142) |
| 143 | [`Oct.Arbor.Skeleton.direct_shape`](Lean/Proofs/OctDirectShape.lean#L61) | [Lean](Kernel/lean-types.txt#L674) · [Kernel](Kernel/statements.txt#L1775) | [Axioms](Kernel/axioms.txt#L143) |
| 144 | [`Oct.Arbor.Skeleton.local_to_global`](Lean/Proofs/OctDirectLocal.lean#L49) | [Lean](Kernel/lean-types.txt#L682) · [Kernel](Kernel/statements.txt#L1798) | [Axioms](Kernel/axioms.txt#L144) |
| 145 | [`Oct.Arbor.Skeleton.sides_network`](Lean/Proofs/OctDirectPlane.lean#L37) | [Lean](Kernel/lean-types.txt#L685) · [Kernel](Kernel/statements.txt#L1806) | [Axioms](Kernel/axioms.txt#L145) |
| 146 | [`Oct.Arbor.Skeleton.planar_formula`](Lean/Proofs/OctDirectPlane.lean#L87) | [Lean](Kernel/lean-types.txt#L687) · [Kernel](Kernel/statements.txt#L1812) | [Axioms](Kernel/axioms.txt#L146) |
| 147 | [`Oct.Direct.norming`](Lean/Proofs/OctDirectForce.lean#L20) | [Lean](Kernel/lean-types.txt#L695) · [Kernel](Kernel/statements.txt#L1833) | [Axioms](Kernel/axioms.txt#L147) |
| 148 | [`Oct.Direct.equilibrium`](Lean/Proofs/OctDirectEdges.lean#L41) | [Lean](Kernel/lean-types.txt#L699) · [Kernel](Kernel/statements.txt#L1847) | [Axioms](Kernel/axioms.txt#L148) |
| 149 | [`Oct.Direct.pair_test`](Lean/Proofs/OctDirectPair.lean#L25) | [Lean](Kernel/lean-types.txt#L704) · [Kernel](Kernel/statements.txt#L1860) | [Axioms](Kernel/axioms.txt#L149) |
| 150 | [`Oct.Direct.star_degree`](Lean/Proofs/OctDirectPair.lean#L45) | [Lean](Kernel/lean-types.txt#L707) · [Kernel](Kernel/statements.txt#L1872) | [Axioms](Kernel/axioms.txt#L150) |
| 151 | [`Oct.Direct.two_cross_move`](Lean/Proofs/OctDirectNeighborMove.lean#L97) | [Lean](Kernel/lean-types.txt#L715) · [Kernel](Kernel/statements.txt#L1894) | [Axioms](Kernel/axioms.txt#L151) |
| 152 | [`Oct.Direct.tripod_move`](Lean/Proofs/OctDirectNeighbor.lean#L75) | [Lean](Kernel/lean-types.txt#L717) · [Kernel](Kernel/statements.txt#L1908) | [Axioms](Kernel/axioms.txt#L152) |
| 153 | [`Oct.Direct.star_tripod`](Lean/Proofs/OctDirectStar.lean#L56) | [Lean](Kernel/lean-types.txt#L721) · [Kernel](Kernel/statements.txt#L1923) | [Axioms](Kernel/axioms.txt#L153) |
| 154 | [`Oct.Direct.star_cross`](Lean/Proofs/OctDirectStar.lean#L82) | [Lean](Kernel/lean-types.txt#L730) · [Kernel](Kernel/statements.txt#L1941) | [Axioms](Kernel/axioms.txt#L154) |
| 155 | [`Oct.Direct.sync_local`](Lean/Proofs/OctDirectSync.lean#L85) | [Lean](Kernel/lean-types.txt#L735) · [Kernel](Kernel/statements.txt#L1960) | [Axioms](Kernel/axioms.txt#L155) |
| 156 | [`Oct.Direct.sync`](Lean/Proofs/OctDirectSync.lean#L115) | [Lean](Kernel/lean-types.txt#L743) · [Kernel](Kernel/statements.txt#L1974) | [Axioms](Kernel/axioms.txt#L156) |
| 157 | [`Oct.Direct.chord_travel`](Lean/Proofs/OctDirectCompassBase.lean#L15) | [Lean](Kernel/lean-types.txt#L750) · [Kernel](Kernel/statements.txt#L1986) | [Axioms](Kernel/axioms.txt#L157) |
| 158 | [`Oct.Direct.chord_between`](Lean/Proofs/OctDirectCompassBase.lean#L108) | [Lean](Kernel/lean-types.txt#L751) · [Kernel](Kernel/statements.txt#L1988) | [Axioms](Kernel/axioms.txt#L158) |
| 159 | [`Oct.Direct.compass_of_weight`](Lean/Proofs/OctDirectCompassBase.lean#L85) | [Lean](Kernel/lean-types.txt#L755) · [Kernel](Kernel/statements.txt#L2001) | [Axioms](Kernel/axioms.txt#L159) |
| 160 | [`Oct.Direct.layout_chord`](Lean/Proofs/OctDirectCompass.lean#L46) | [Lean](Kernel/lean-types.txt#L758) · [Kernel](Kernel/statements.txt#L2011) | [Axioms](Kernel/axioms.txt#L160) |
| 161 | [`Oct.Direct.layout_price`](Lean/Proofs/OctDirectCompass.lean#L49) | [Lean](Kernel/lean-types.txt#L762) · [Kernel](Kernel/statements.txt#L2018) | [Axioms](Kernel/axioms.txt#L161) |
| 162 | [`Oct.Direct.choose_plane`](Lean/Proofs/OctDirectSquare.lean#L44) | [Lean](Kernel/lean-types.txt#L765) · [Kernel](Kernel/statements.txt#L2025) | [Axioms](Kernel/axioms.txt#L162) |
| 163 | [`Oct.Direct.pruned_choice`](Lean/Proofs/OctDirectReduced.lean#L17) | [Lean](Kernel/lean-types.txt#L767) · [Kernel](Kernel/statements.txt#L2033) | [Axioms](Kernel/axioms.txt#L163) |
| 164 | [`Oct.Direct.all_primary`](Lean/Proofs/OctDirectReduced.lean#L50) | [Lean](Kernel/lean-types.txt#L768) · [Kernel](Kernel/statements.txt#L2039) | [Axioms](Kernel/axioms.txt#L164) |
| 165 | [`Oct.Direct.all_pruned`](Lean/Proofs/OctDirectReduced.lean#L59) | [Lean](Kernel/lean-types.txt#L776) · [Kernel](Kernel/statements.txt#L2053) | [Axioms](Kernel/axioms.txt#L165) |
| 166 | [`Oct.Direct.Live.size`](Lean/Proofs/OctDirectBare.lean#L94) | [Lean](Kernel/lean-types.txt#L783) · [Kernel](Kernel/statements.txt#L2066) | [Axioms](Kernel/axioms.txt#L166) |
| 167 | [`Oct.Direct.Live.bill`](Lean/Proofs/OctDirectIncidence.lean#L76) | [Lean](Kernel/lean-types.txt#L785) · [Kernel](Kernel/statements.txt#L2072) | [Axioms](Kernel/axioms.txt#L167) |
| 168 | [`Oct.Direct.Live.star`](Lean/Proofs/OctDirectReplace.lean#L83) | [Lean](Kernel/lean-types.txt#L792) · [Kernel](Kernel/statements.txt#L2084) | [Axioms](Kernel/axioms.txt#L168) |
| 169 | [`Oct.Direct.Live.degree_max`](Lean/Proofs/OctDirectReplace.lean#L98) | [Lean](Kernel/lean-types.txt#L794) · [Kernel](Kernel/statements.txt#L2090) | [Axioms](Kernel/axioms.txt#L169) |
| 170 | [`Oct.Direct.Live.no_two`](Lean/Proofs/OctDirectExclude.lean#L17) | [Lean](Kernel/lean-types.txt#L796) · [Kernel](Kernel/statements.txt#L2096) | [Axioms](Kernel/axioms.txt#L170) |
| 171 | [`Oct.Direct.Live.no_tripod`](Lean/Proofs/OctDirectExclude.lean#L26) | [Lean](Kernel/lean-types.txt#L799) · [Kernel](Kernel/statements.txt#L2103) | [Axioms](Kernel/axioms.txt#L171) |
| 172 | [`Oct.Direct.Pruned.isolated`](Lean/Proofs/OctDirectExclude.lean#L41) | [Lean](Kernel/lean-types.txt#L802) · [Kernel](Kernel/statements.txt#L2110) | [Axioms](Kernel/axioms.txt#L172) |
| 173 | [`Oct.Direct.pruned_full`](Lean/Proofs/OctDirectFull.lean#L38) | [Lean](Kernel/lean-types.txt#L804) · [Kernel](Kernel/statements.txt#L2116) | [Axioms](Kernel/axioms.txt#L173) |
| 174 | [`Oct.Direct.full_formula`](Lean/Proofs/OctDirectFullShape.lean#L44) | [Lean](Kernel/lean-types.txt#L811) · [Kernel](Kernel/statements.txt#L2137) | [Axioms](Kernel/axioms.txt#L174) |
| 175 | [`Oct.Direct.trivalent_full`](Lean/Proofs/OctDirectFullShape.lean#L69) | [Lean](Kernel/lean-types.txt#L822) · [Kernel](Kernel/statements.txt#L2161) | [Axioms](Kernel/axioms.txt#L175) |
| 176 | [`Oct.Direct.secondary_selection`](Lean/Proofs/OctDirectSelection.lean#L29) | [Lean](Kernel/lean-types.txt#L824) · [Kernel](Kernel/statements.txt#L2168) | [Axioms](Kernel/axioms.txt#L176) |
| 177 | [`Oct.Direct.equality_selection`](Lean/Proofs/OctDirectSelection.lean#L41) | [Lean](Kernel/lean-types.txt#L826) · [Kernel](Kernel/statements.txt#L2174) | [Axioms](Kernel/axioms.txt#L177) |
| 178 | [`Oct.Direct.selected_or_split`](Lean/Proofs/OctDirectSelection.lean#L49) | [Lean](Kernel/lean-types.txt#L829) · [Kernel](Kernel/statements.txt#L2181) | [Axioms](Kernel/axioms.txt#L178) |
| 179 | [`Oct.Direct.unoriented_weight`](Lean/Proofs/OctDirectRods.lean#L15) | [Lean](Kernel/lean-types.txt#L831) · [Kernel](Kernel/statements.txt#L2193) | [Axioms](Kernel/axioms.txt#L179) |
| 180 | [`Oct.Direct.restore_rods`](Lean/Proofs/OctDirectRods.lean#L33) | [Lean](Kernel/lean-types.txt#L834) · [Kernel](Kernel/statements.txt#L2200) | [Axioms](Kernel/axioms.txt#L180) |
| 181 | [`Oct.Direct.rigid_rods`](Lean/Proofs/OctDirectRods.lean#L51) | [Lean](Kernel/lean-types.txt#L841) · [Kernel](Kernel/statements.txt#L2217) | [Axioms](Kernel/axioms.txt#L181) |
| 182 | [`Oct.Direct.pruned_split`](Lean/Proofs/OctDirectSplit.lean#L122) | [Lean](Kernel/lean-types.txt#L849) · [Kernel](Kernel/statements.txt#L2235) | [Axioms](Kernel/axioms.txt#L182) |
| 183 | [`Oct.Direct.pruned_split_nodes`](Lean/Proofs/OctDirectSplit.lean#L86) | [Lean](Kernel/lean-types.txt#L856) · [Kernel](Kernel/statements.txt#L2257) | [Axioms](Kernel/axioms.txt#L183) |
| 184 | [`Oct.Direct.Standard.single`](Lean/Proofs/OctDirectStandard.lean#L22) | [Lean](Kernel/lean-types.txt#L867) · [Kernel](Kernel/statements.txt#L2282) | [Axioms](Kernel/axioms.txt#L184) |
| 185 | [`Oct.Direct.Standard.join`](Lean/Proofs/OctDirectStandard.lean#L28) | [Lean](Kernel/lean-types.txt#L873) · [Kernel](Kernel/statements.txt#L2290) | [Axioms](Kernel/axioms.txt#L185) |
| 186 | [`Oct.Direct.pruned_standard`](Lean/Proofs/OctDirectStandard.lean#L43) | [Lean](Kernel/lean-types.txt#L876) · [Kernel](Kernel/statements.txt#L2296) | [Axioms](Kernel/axioms.txt#L186) |
| 187 | [`Oct.Direct.standard_primary`](Lean/Proofs/OctDirectStandard.lean#L67) | [Lean](Kernel/lean-types.txt#L878) · [Kernel](Kernel/statements.txt#L2302) | [Axioms](Kernel/axioms.txt#L187) |
| 188 | [`Oct.Direct.reduced_standard`](Lean/Proofs/OctDirectStandard.lean#L73) | [Lean](Kernel/lean-types.txt#L884) · [Kernel](Kernel/statements.txt#L2316) | [Axioms](Kernel/axioms.txt#L188) |
| 189 | [`Oct.Direct.primary_prune`](Lean/Proofs/OctDirectStandardCover.lean#L91) | [Lean](Kernel/lean-types.txt#L889) · [Kernel](Kernel/statements.txt#L2328) | [Axioms](Kernel/axioms.txt#L189) |
| 190 | [`Oct.Direct.primary_drawing`](Lean/Proofs/OctDirectStandardCover.lean#L142) | [Lean](Kernel/lean-types.txt#L893) · [Kernel](Kernel/statements.txt#L2337) | [Axioms](Kernel/axioms.txt#L190) |
| 191 | [`Oct.Direct.primary_trace`](Lean/Proofs/OctDirectStandardCover.lean#L149) | [Lean](Kernel/lean-types.txt#L899) · [Kernel](Kernel/statements.txt#L2350) | [Axioms](Kernel/axioms.txt#L191) |
| 192 | [`Oct.Direct.finite_images`](Lean/Proofs/OctDirectCompactFamily.lean#L67) | [Lean](Kernel/lean-types.txt#L906) · [Kernel](Kernel/statements.txt#L2365) | [Axioms](Kernel/axioms.txt#L192) |
| 193 | [`Oct.Direct.StandardImage.optimal`](Lean/Proofs/OctDirectCompact.lean#L29) | [Lean](Kernel/lean-types.txt#L907) · [Kernel](Kernel/statements.txt#L2369) | [Axioms](Kernel/axioms.txt#L193) |
| 194 | [`Oct.Direct.compact_iff`](Lean/Proofs/OctDirectCompact.lean#L66) | [Lean](Kernel/lean-types.txt#L909) · [Kernel](Kernel/statements.txt#L2373) | [Axioms](Kernel/axioms.txt#L194) |
| 195 | [`Oct.Direct.finite_compact`](Lean/Proofs/OctDirectCompact.lean#L72) | [Lean](Kernel/lean-types.txt#L911) · [Kernel](Kernel/statements.txt#L2379) | [Axioms](Kernel/axioms.txt#L195) |
| 196 | [`Oct.Direct.candidates_iff`](Lean/Proofs/OctDirectCompact.lean#L77) | [Lean](Kernel/lean-types.txt#L913) · [Kernel](Kernel/statements.txt#L2385) | [Axioms](Kernel/axioms.txt#L196) |
| 197 | [`Oct.Unfold.At.vertex`](Lean/Proofs/OctUnfoldArc.lean#L32) | [Lean](Kernel/lean-types.txt#L915) · [Kernel](Kernel/statements.txt#L2391) | [Axioms](Kernel/axioms.txt#L197) |
| 198 | [`Oct.Unfold.Run.mono`](Lean/Proofs/OctUnfoldArc.lean#L67) | [Lean](Kernel/lean-types.txt#L919) · [Kernel](Kernel/statements.txt#L2400) | [Axioms](Kernel/axioms.txt#L198) |
| 199 | [`Oct.Unfold.Run.symm`](Lean/Proofs/OctUnfoldArc.lean#L72) | [Lean](Kernel/lean-types.txt#L922) · [Kernel](Kernel/statements.txt#L2407) | [Axioms](Kernel/axioms.txt#L199) |
| 200 | [`Oct.Unfold.Run.cost`](Lean/Proofs/OctUnfoldDecode.lean#L26) | [Lean](Kernel/lean-types.txt#L925) · [Kernel](Kernel/statements.txt#L2414) | [Axioms](Kernel/axioms.txt#L200) |

### Targets 201 to 300

| No. | Lean source | Type displays | Lean dependencies |
| ---: | --- | --- | --- |
| 201 | [`Oct.Unfold.start`](Lean/Proofs/OctUnfoldExtend.lean#L17) | [Lean](Kernel/lean-types.txt#L931) · [Kernel](Kernel/statements.txt#L2424) | [Axioms](Kernel/axioms.txt#L201) |
| 202 | [`Oct.Unfold.extend`](Lean/Proofs/OctUnfoldExtend.lean#L25) | [Lean](Kernel/lean-types.txt#L934) · [Kernel](Kernel/statements.txt#L2432) | [Axioms](Kernel/axioms.txt#L202) |
| 203 | [`Oct.Unfold.grow`](Lean/Proofs/OctUnfoldGrow.lean#L22) | [Lean](Kernel/lean-types.txt#L939) · [Kernel](Kernel/statements.txt#L2444) | [Axioms](Kernel/axioms.txt#L203) |
| 204 | [`Oct.Unfold.price_lift`](Lean/Proofs/OctUnfoldDrawing.lean#L35) | [Lean](Kernel/lean-types.txt#L943) · [Kernel](Kernel/statements.txt#L2454) | [Axioms](Kernel/axioms.txt#L204) |
| 205 | [`Oct.Unfold.draw`](Lean/Proofs/OctUnfoldDrawing.lean#L71) | [Lean](Kernel/lean-types.txt#L949) · [Kernel](Kernel/statements.txt#L2466) | [Axioms](Kernel/axioms.txt#L205) |
| 206 | [`Oct.Unfold.DrawingOf.mesh`](Lean/Proofs/OctUnfoldMesh.lean#L27) | [Lean](Kernel/lean-types.txt#L952) · [Kernel](Kernel/statements.txt#L2479) | [Axioms](Kernel/axioms.txt#L206) |
| 207 | [`Oct.Unfold.orient`](Lean/Proofs/OctUnfoldOrder.lean#L107) | [Lean](Kernel/lean-types.txt#L956) · [Kernel](Kernel/statements.txt#L2496) | [Axioms](Kernel/axioms.txt#L207) |
| 208 | [`Oct.Unfold.straight`](Lean/Proofs/OctUnfoldStraight.lean#L49) | [Lean](Kernel/lean-types.txt#L959) · [Kernel](Kernel/statements.txt#L2503) | [Axioms](Kernel/axioms.txt#L208) |
| 209 | [`Oct.Unfold.price_scale`](Lean/Proofs/OctUnfoldPrice.lean#L18) | [Lean](Kernel/lean-types.txt#L966) · [Kernel](Kernel/statements.txt#L2519) | [Axioms](Kernel/axioms.txt#L209) |
| 210 | [`Oct.Unfold.carry`](Lean/Proofs/OctUnfoldCarry.lean#L35) | [Lean](Kernel/lean-types.txt#L970) · [Kernel](Kernel/statements.txt#L2529) | [Axioms](Kernel/axioms.txt#L210) |
| 211 | [`Oct.Unfold.separate`](Lean/Proofs/OctUnfoldBarrier.lean#L18) | [Lean](Kernel/lean-types.txt#L978) · [Kernel](Kernel/statements.txt#L2547) | [Axioms](Kernel/axioms.txt#L211) |
| 212 | [`Oct.Unfold.force`](Lean/Proofs/OctUnfoldBarrier.lean#L38) | [Lean](Kernel/lean-types.txt#L984) · [Kernel](Kernel/statements.txt#L2562) | [Axioms](Kernel/axioms.txt#L212) |
| 213 | [`Oct.Unfold.place`](Lean/Proofs/OctUnfoldPlace.lean#L21) | [Lean](Kernel/lean-types.txt#L988) · [Kernel](Kernel/statements.txt#L2577) | [Axioms](Kernel/axioms.txt#L213) |
| 214 | [`Oct.Unfold.one_block`](Lean/Proofs/OctUnfoldRule.lean#L22) | [Lean](Kernel/lean-types.txt#L998) · [Kernel](Kernel/statements.txt#L2598) | [Axioms](Kernel/axioms.txt#L214) |
| 215 | [`Oct.Unfold.full_rule`](Lean/Proofs/OctUnfoldRule.lean#L63) | [Lean](Kernel/lean-types.txt#L1008) · [Kernel](Kernel/statements.txt#L2616) | [Axioms](Kernel/axioms.txt#L215) |
| 216 | [`Oct.every_reduced`](Lean/Proofs/OctEveryMinimum.lean#L18) | [Lean](Kernel/lean-types.txt#L1009) · [Kernel](Kernel/statements.txt#L2618) | [Axioms](Kernel/axioms.txt#L216) |
| 217 | [`Oct.every_direction`](Lean/Proofs/OctEveryMinimum.lean#L25) | [Lean](Kernel/lean-types.txt#L1013) · [Kernel](Kernel/statements.txt#L2629) | [Axioms](Kernel/axioms.txt#L217) |
| 218 | [`Oct.every_drawing`](Lean/Proofs/OctEveryMinimum.lean#L32) | [Lean](Kernel/lean-types.txt#L1018) · [Kernel](Kernel/statements.txt#L2641) | [Axioms](Kernel/axioms.txt#L218) |
| 219 | [`Oct.every_trace`](Lean/Proofs/OctEveryMinimum.lean#L36) | [Lean](Kernel/lean-types.txt#L1021) · [Kernel](Kernel/statements.txt#L2648) | [Axioms](Kernel/axioms.txt#L219) |
| 220 | [`Oct.every_compact`](Lean/Proofs/OctEveryMinimum.lean#L41) | [Lean](Kernel/lean-types.txt#L1025) · [Kernel](Kernel/statements.txt#L2656) | [Axioms](Kernel/axioms.txt#L220) |
| 221 | [`Oct.finitely_many_compact`](Lean/Proofs/OctEveryMinimum.lean#L45) | [Lean](Kernel/lean-types.txt#L1027) · [Kernel](Kernel/statements.txt#L2662) | [Axioms](Kernel/axioms.txt#L221) |
| 222 | [`Oct.sharp_image_data`](Lean/Proofs/OctEveryMinimum.lean#L49) | [Lean](Kernel/lean-types.txt#L1029) · [Kernel](Kernel/statements.txt#L2668) | [Axioms](Kernel/axioms.txt#L222) |
| 223 | [`Oct.compact_sharp_iff`](Lean/Proofs/OctEveryMinimum.lean#L59) | [Lean](Kernel/lean-types.txt#L1034) · [Kernel](Kernel/statements.txt#L2678) | [Axioms](Kernel/axioms.txt#L223) |
| 224 | [`Oct.Direct.connected_capture`](Lean/Proofs/OctDirectConnectedCapture.lean#L12) | [Lean](Kernel/lean-types.txt#L1042) · [Kernel](Kernel/statements.txt#L2697) | [Axioms](Kernel/axioms.txt#L224) |
| 225 | [`Oct.Direct.CutImage.contact`](Lean/Proofs/OctDirectConnectedCapture.lean#L44) | [Lean](Kernel/lean-types.txt#L1046) · [Kernel](Kernel/statements.txt#L2705) | [Axioms](Kernel/axioms.txt#L225) |
| 226 | [`Oct.Direct.CutImage.trace_forced`](Lean/Proofs/OctDirectConnected.lean#L65) | [Lean](Kernel/lean-types.txt#L1050) · [Kernel](Kernel/statements.txt#L2715) | [Axioms](Kernel/axioms.txt#L226) |
| 227 | [`Oct.Direct.StandardImage.required`](Lean/Proofs/OctDirectConnected.lean#L87) | [Lean](Kernel/lean-types.txt#L1054) · [Kernel](Kernel/statements.txt#L2725) | [Axioms](Kernel/axioms.txt#L227) |
| 228 | [`Oct.Direct.connected_standard`](Lean/Proofs/OctDirectConnected.lean#L105) | [Lean](Kernel/lean-types.txt#L1056) · [Kernel](Kernel/statements.txt#L2731) | [Axioms](Kernel/axioms.txt#L228) |
| 229 | [`Oct.Direct.connected_iff`](Lean/Proofs/OctDirectConnected.lean#L112) | [Lean](Kernel/lean-types.txt#L1060) · [Kernel](Kernel/statements.txt#L2739) | [Axioms](Kernel/axioms.txt#L229) |
| 230 | [`Oct.Direct.connected_compact`](Lean/Proofs/OctDirectConnected.lean#L118) | [Lean](Kernel/lean-types.txt#L1062) · [Kernel](Kernel/statements.txt#L2745) | [Axioms](Kernel/axioms.txt#L230) |
| 231 | [`Oct.Direct.finite_connected`](Lean/Proofs/OctDirectConnected.lean#L121) | [Lean](Kernel/lean-types.txt#L1064) · [Kernel](Kernel/statements.txt#L2751) | [Axioms](Kernel/axioms.txt#L231) |
| 232 | [`Oct.every_connected`](Lean/Proofs/OctAllImages.lean#L14) | [Lean](Kernel/lean-types.txt#L1066) · [Kernel](Kernel/statements.txt#L2757) | [Axioms](Kernel/axioms.txt#L232) |
| 233 | [`Oct.compact_at_equality`](Lean/Proofs/OctAllImages.lean#L18) | [Lean](Kernel/lean-types.txt#L1068) · [Kernel](Kernel/statements.txt#L2763) | [Axioms](Kernel/axioms.txt#L233) |
| 234 | [`Oct.finitely_many_connected`](Lean/Proofs/OctAllImages.lean#L22) | [Lean](Kernel/lean-types.txt#L1070) · [Kernel](Kernel/statements.txt#L2769) | [Axioms](Kernel/axioms.txt#L234) |
| 235 | [`Oct.image_criterion`](Lean/Proofs/OctAllImages.lean#L26) | [Lean](Kernel/lean-types.txt#L1072) · [Kernel](Kernel/statements.txt#L2775) | [Axioms](Kernel/axioms.txt#L235) |
| 236 | [`Oct.connected_sharp_iff`](Lean/Proofs/OctAllImages.lean#L30) | [Lean](Kernel/lean-types.txt#L1074) · [Kernel](Kernel/statements.txt#L2781) | [Axioms](Kernel/axioms.txt#L236) |
| 237 | [`Oct.sharp_hausdorff_images`](Lean/Proofs/OctAllImages.lean#L43) | [Lean](Kernel/lean-types.txt#L1081) · [Kernel](Kernel/statements.txt#L2799) | [Axioms](Kernel/axioms.txt#L237) |
| 238 | [`Oct.Images.glue`](Lean/Proofs/OctImageJoint.lean#L52) | [Lean](Kernel/lean-types.txt#L1086) · [Kernel](Kernel/statements.txt#L2817) | [Axioms](Kernel/axioms.txt#L238) |
| 239 | [`Oct.Images.marks`](Lean/Proofs/OctImageSubsets.lean#L31) | [Lean](Kernel/lean-types.txt#L1090) · [Kernel](Kernel/statements.txt#L2826) | [Axioms](Kernel/axioms.txt#L239) |
| 240 | [`Oct.Images.piece_conn`](Lean/Proofs/OctImageClip.lean#L37) | [Lean](Kernel/lean-types.txt#L1093) · [Kernel](Kernel/statements.txt#L2834) | [Axioms](Kernel/axioms.txt#L240) |
| 241 | [`Oct.Images.cost_split`](Lean/Proofs/OctImageAtomic.lean#L19) | [Lean](Kernel/lean-types.txt#L1095) · [Kernel](Kernel/statements.txt#L2840) | [Axioms](Kernel/axioms.txt#L241) |
| 242 | [`Oct.Images.force_both`](Lean/Proofs/OctImageAtomic.lean#L34) | [Lean](Kernel/lean-types.txt#L1099) · [Kernel](Kernel/statements.txt#L2849) | [Axioms](Kernel/axioms.txt#L242) |
| 243 | [`Oct.Images.indivisible`](Lean/Proofs/OctImageAtomic.lean#L44) | [Lean](Kernel/lean-types.txt#L1103) · [Kernel](Kernel/statements.txt#L2856) | [Axioms](Kernel/axioms.txt#L243) |
| 244 | [`Oct.Images.side`](Lean/Proofs/OctImageSide.lean#L19) | [Lean](Kernel/lean-types.txt#L1107) · [Kernel](Kernel/statements.txt#L2867) | [Axioms](Kernel/axioms.txt#L244) |
| 245 | [`Oct.Images.locate`](Lean/Proofs/OctImageSide.lean#L51) | [Lean](Kernel/lean-types.txt#L1110) · [Kernel](Kernel/statements.txt#L2874) | [Axioms](Kernel/axioms.txt#L245) |
| 246 | [`Oct.Images.recover`](Lean/Proofs/OctImageDecomposition.lean#L16) | [Lean](Kernel/lean-types.txt#L1113) · [Kernel](Kernel/statements.txt#L2885) | [Axioms](Kernel/axioms.txt#L246) |
| 247 | [`Oct.Images.same_sites`](Lean/Proofs/OctImageDecomposition.lean#L26) | [Lean](Kernel/lean-types.txt#L1116) · [Kernel](Kernel/statements.txt#L2892) | [Axioms](Kernel/axioms.txt#L247) |
| 248 | [`Oct.Images.same_iff`](Lean/Proofs/OctImageDecomposition.lean#L30) | [Lean](Kernel/lean-types.txt#L1119) · [Kernel](Kernel/statements.txt#L2899) | [Axioms](Kernel/axioms.txt#L248) |
| 249 | [`Oct.Images.names_bij`](Lean/Proofs/OctImageDecomposition.lean#L37) | [Lean](Kernel/lean-types.txt#L1122) · [Kernel](Kernel/statements.txt#L2905) | [Axioms](Kernel/axioms.txt#L249) |
| 250 | [`Oct.Images.bijection`](Lean/Proofs/OctImageDecomposition.lean#L52) | [Lean](Kernel/lean-types.txt#L1124) · [Kernel](Kernel/statements.txt#L2910) | [Axioms](Kernel/axioms.txt#L250) |
| 251 | [`Oct.Images.count`](Lean/Proofs/OctImageDecomposition.lean#L57) | [Lean](Kernel/lean-types.txt#L1126) · [Kernel](Kernel/statements.txt#L2916) | [Axioms](Kernel/axioms.txt#L251) |
| 252 | [`Oct.Images.upper`](Lean/Proofs/OctImageDecomposition.lean#L61) | [Lean](Kernel/lean-types.txt#L1128) · [Kernel](Kernel/statements.txt#L2923) | [Axioms](Kernel/axioms.txt#L252) |
| 253 | [`Oct.Lattice.Assembly.Block.agree`](Lean/Proofs/OctBlockNamesOrder.lean#L100) | [Lean](Kernel/lean-types.txt#L1130) · [Kernel](Kernel/statements.txt#L2931) | [Axioms](Kernel/axioms.txt#L253) |
| 254 | [`Oct.Lattice.Assembly.Block.match_tips`](Lean/Proofs/OctBlockNamesOrder.lean#L61) | [Lean](Kernel/lean-types.txt#L1133) · [Kernel](Kernel/statements.txt#L2940) | [Axioms](Kernel/axioms.txt#L254) |
| 255 | [`Oct.Lattice.Assembly.Block.rods_eq_of_sites`](Lean/Proofs/OctBlockNamesTree.lean#L59) | [Lean](Kernel/lean-types.txt#L1136) · [Kernel](Kernel/statements.txt#L2949) | [Axioms](Kernel/axioms.txt#L255) |
| 256 | [`Oct.Lattice.Assembly.Block.trace_eq_of_sites`](Lean/Proofs/OctBlockNamesTree.lean#L72) | [Lean](Kernel/lean-types.txt#L1138) · [Kernel](Kernel/statements.txt#L2955) | [Axioms](Kernel/axioms.txt#L256) |
| 257 | [`Oct.Direct.layout_names`](Lean/Proofs/OctBlockNames.lean#L20) | [Lean](Kernel/lean-types.txt#L1140) · [Kernel](Kernel/statements.txt#L2961) | [Axioms](Kernel/axioms.txt#L257) |
| 258 | [`Oct.Direct.trace_same_sites`](Lean/Proofs/OctBlockNames.lean#L62) | [Lean](Kernel/lean-types.txt#L1142) · [Kernel](Kernel/statements.txt#L2966) | [Axioms](Kernel/axioms.txt#L258) |
| 259 | [`Oct.Direct.Eligible.in_pool`](Lean/Proofs/OctBlockNamesSlots.lean#L99) | [Lean](Kernel/lean-types.txt#L1146) · [Kernel](Kernel/statements.txt#L2973) | [Axioms](Kernel/axioms.txt#L259) |
| 260 | [`Oct.Direct.blockPool_card`](Lean/Proofs/OctBlockNamesSlots.lean#L96) | [Lean](Kernel/lean-types.txt#L1148) · [Kernel](Kernel/statements.txt#L2978) | [Axioms](Kernel/axioms.txt#L260) |
| 261 | [`Oct.Direct.candidates_card`](Lean/Proofs/OctBlockNames.lean#L66) | [Lean](Kernel/lean-types.txt#L1149) · [Kernel](Kernel/statements.txt#L2982) | [Axioms](Kernel/axioms.txt#L261) |
| 262 | [`Oct.Direct.standard_image_bound`](Lean/Proofs/OctBlockNames.lean#L79) | [Lean](Kernel/lean-types.txt#L1151) · [Kernel](Kernel/statements.txt#L2988) | [Axioms](Kernel/axioms.txt#L262) |
| 263 | [`Oct.Switch.plan_pattern`](Lean/Proofs/OctSwitchBoard.lean#L71) | [Lean](Kernel/lean-types.txt#L1153) · [Kernel](Kernel/statements.txt#L2994) | [Axioms](Kernel/axioms.txt#L263) |
| 264 | [`Oct.Switch.board_size`](Lean/Proofs/OctSwitchBoard.lean#L86) | [Lean](Kernel/lean-types.txt#L1154) · [Kernel](Kernel/statements.txt#L2998) | [Axioms](Kernel/axioms.txt#L264) |
| 265 | [`Oct.Switch.board_exact`](Lean/Proofs/OctSwitchBoard.lean#L92) | [Lean](Kernel/lean-types.txt#L1155) · [Kernel](Kernel/statements.txt#L3002) | [Axioms](Kernel/axioms.txt#L265) |
| 266 | [`Oct.Switch.families_eq`](Lean/Proofs/OctSwitchCount.lean#L11) | [Lean](Kernel/lean-types.txt#L1156) · [Kernel](Kernel/statements.txt#L3004) | [Axioms](Kernel/axioms.txt#L266) |
| 267 | [`Oct.Switch.exact_count`](Lean/Proofs/OctSwitchCount.lean#L18) | [Lean](Kernel/lean-types.txt#L1157) · [Kernel](Kernel/statements.txt#L3008) | [Axioms](Kernel/axioms.txt#L267) |
| 268 | [`Oct.Switch.multiplicity`](Lean/Proofs/OctSwitchCount.lean#L23) | [Lean](Kernel/lean-types.txt#L1158) · [Kernel](Kernel/statements.txt#L3013) | [Axioms](Kernel/axioms.txt#L268) |
| 269 | [`Oct.Switch.Frame.pattern_subset`](Lean/Proofs/OctSwitchForce.lean#L87) | [Lean](Kernel/lean-types.txt#L1160) · [Kernel](Kernel/statements.txt#L3022) | [Axioms](Kernel/axioms.txt#L269) |
| 270 | [`Oct.Switch.grid_spacing`](Lean/Proofs/OctSwitchGrid.lean#L78) | [Lean](Kernel/lean-types.txt#L1162) · [Kernel](Kernel/statements.txt#L3029) | [Axioms](Kernel/axioms.txt#L270) |
| 271 | [`Oct.Switch.move_pt`](Lean/Proofs/OctSwitchGrid.lean#L103) | [Lean](Kernel/lean-types.txt#L1163) · [Kernel](Kernel/statements.txt#L3033) | [Axioms](Kernel/axioms.txt#L271) |
| 272 | [`Oct.Switch.choices_card`](Lean/Proofs/OctSwitchLower.lean#L92) | [Lean](Kernel/lean-types.txt#L1164) · [Kernel](Kernel/statements.txt#L3037) | [Axioms](Kernel/axioms.txt#L272) |
| 273 | [`Oct.Switch.choices_layout`](Lean/Proofs/OctSwitchLower.lean#L102) | [Lean](Kernel/lean-types.txt#L1165) · [Kernel](Kernel/statements.txt#L3039) | [Axioms](Kernel/axioms.txt#L273) |
| 274 | [`Oct.Switch.I_sites`](Lean/Proofs/OctSwitchPieces.lean#L17) | [Lean](Kernel/lean-types.txt#L1167) · [Kernel](Kernel/statements.txt#L3048) | [Axioms](Kernel/axioms.txt#L274) |
| 275 | [`Oct.Switch.J_sites`](Lean/Proofs/OctSwitchPieces.lean#L32) | [Lean](Kernel/lean-types.txt#L1168) · [Kernel](Kernel/statements.txt#L3052) | [Axioms](Kernel/axioms.txt#L275) |
| 276 | [`Oct.Switch.Packet.join`](Lean/Proofs/OctSwitchPieces.lean#L99) | [Lean](Kernel/lean-types.txt#L1169) · [Kernel](Kernel/statements.txt#L3056) | [Axioms](Kernel/axioms.txt#L276) |
| 277 | [`Oct.Switch.grid_shape`](Lean/Proofs/OctSwitchShape.lean#L99) | [Lean](Kernel/lean-types.txt#L1171) · [Kernel](Kernel/statements.txt#L3062) | [Axioms](Kernel/axioms.txt#L277) |
| 278 | [`Oct.Switch.table_A`](Lean/Proofs/OctSwitchTable.lean#L74) | [Lean](Kernel/lean-types.txt#L1174) · [Kernel](Kernel/statements.txt#L3070) | [Axioms](Kernel/axioms.txt#L278) |
| 279 | [`Oct.Switch.table_B`](Lean/Proofs/OctSwitchTable.lean#L75) | [Lean](Kernel/lean-types.txt#L1176) · [Kernel](Kernel/statements.txt#L3076) | [Axioms](Kernel/axioms.txt#L279) |
| 280 | [`Oct.Switch.table_M`](Lean/Proofs/OctSwitchTable.lean#L76) | [Lean](Kernel/lean-types.txt#L1178) · [Kernel](Kernel/statements.txt#L3082) | [Axioms](Kernel/axioms.txt#L280) |
| 281 | [`Oct.Switch.choices_complete`](Lean/Proofs/OctSwitchUpper.lean#L52) | [Lean](Kernel/lean-types.txt#L1182) · [Kernel](Kernel/statements.txt#L3091) | [Axioms](Kernel/axioms.txt#L281) |
| 282 | [`Oct.Switch.choices_iff`](Lean/Proofs/OctSwitchUpper.lean#L65) | [Lean](Kernel/lean-types.txt#L1184) · [Kernel](Kernel/statements.txt#L3097) | [Axioms](Kernel/axioms.txt#L282) |
| 283 | [`Oct.Recover.match_frame`](Lean/Proofs/OctRecoverAlign.lean#L64) | [Lean](Kernel/lean-types.txt#L1187) · [Kernel](Kernel/statements.txt#L3107) | [Axioms](Kernel/axioms.txt#L283) |
| 284 | [`Oct.Recover.tables`](Lean/Proofs/OctRecoverFork.lean#L64) | [Lean](Kernel/lean-types.txt#L1192) · [Kernel](Kernel/statements.txt#L3119) | [Axioms](Kernel/axioms.txt#L284) |
| 285 | [`Oct.Recover.hub_of_three`](Lean/Proofs/OctRecoverFork.lean#L26) | [Lean](Kernel/lean-types.txt#L1197) · [Kernel](Kernel/statements.txt#L3126) | [Axioms](Kernel/axioms.txt#L285) |
| 286 | [`Oct.Recover.hub.frame`](Lean/Proofs/OctRecoverFrame.lean#L136) | [Lean](Kernel/lean-types.txt#L1201) · [Kernel](Kernel/statements.txt#L3136) | [Axioms](Kernel/axioms.txt#L286) |
| 287 | [`Oct.Recover.Frame.beyond`](Lean/Proofs/OctRecoverFrame.lean#L143) | [Lean](Kernel/lean-types.txt#L1203) · [Kernel](Kernel/statements.txt#L3145) | [Axioms](Kernel/axioms.txt#L287) |
| 288 | [`Oct.Recover.common_site`](Lean/Proofs/OctRecoverHub.lean#L61) | [Lean](Kernel/lean-types.txt#L1206) · [Kernel](Kernel/statements.txt#L3157) | [Axioms](Kernel/axioms.txt#L288) |
| 289 | [`Oct.Recover.only_tip`](Lean/Proofs/OctRecoverHub.lean#L88) | [Lean](Kernel/lean-types.txt#L1209) · [Kernel](Kernel/statements.txt#L3165) | [Axioms](Kernel/axioms.txt#L289) |
| 290 | [`Oct.Recover.face_sum`](Lean/Proofs/OctRecoverLong.lean#L28) | [Lean](Kernel/lean-types.txt#L1211) · [Kernel](Kernel/statements.txt#L3171) | [Axioms](Kernel/axioms.txt#L290) |
| 291 | [`Oct.Recover.split_arms`](Lean/Proofs/OctRecoverLong.lean#L79) | [Lean](Kernel/lean-types.txt#L1220) · [Kernel](Kernel/statements.txt#L3189) | [Axioms](Kernel/axioms.txt#L291) |
| 292 | [`Oct.Recover.Frame.matching`](Lean/Proofs/OctRecoverMatch.lean#L42) | [Lean](Kernel/lean-types.txt#L1225) · [Kernel](Kernel/statements.txt#L3200) | [Axioms](Kernel/axioms.txt#L292) |
| 293 | [`Oct.Recover.Shot.resume`](Lean/Proofs/OctRecoverMatch.lean#L76) | [Lean](Kernel/lean-types.txt#L1230) · [Kernel](Kernel/statements.txt#L3210) | [Axioms](Kernel/axioms.txt#L293) |
| 294 | [`Oct.Recover.Shot.transport`](Lean/Proofs/OctRecoverRay.lean#L62) | [Lean](Kernel/lean-types.txt#L1234) · [Kernel](Kernel/statements.txt#L3219) | [Axioms](Kernel/axioms.txt#L294) |
| 295 | [`Oct.Recover.Seen.shot`](Lean/Proofs/OctRecoverRay.lean#L107) | [Lean](Kernel/lean-types.txt#L1237) · [Kernel](Kernel/statements.txt#L3226) | [Axioms](Kernel/axioms.txt#L295) |
| 296 | [`Oct.Recover.terminals_eq`](Lean/Proofs/OctRecoverTerminals.lean#L36) | [Lean](Kernel/lean-types.txt#L1240) · [Kernel](Kernel/statements.txt#L3234) | [Axioms](Kernel/axioms.txt#L296) |
| 297 | [`Oct.Recover.family_eq`](Lean/Proofs/OctRecoverTerminals.lean#L39) | [Lean](Kernel/lean-types.txt#L1243) · [Kernel](Kernel/statements.txt#L3241) | [Axioms](Kernel/axioms.txt#L297) |
| 298 | [`Oct.Recover.unmarked_iff`](Lean/Proofs/OctRecoverTerminals.lean#L44) | [Lean](Kernel/lean-types.txt#L1247) · [Kernel](Kernel/statements.txt#L3248) | [Axioms](Kernel/axioms.txt#L298) |
| 299 | [`Oct.Recover.exact_terminals`](Lean/Proofs/OctRecoverTerminals.lean#L48) | [Lean](Kernel/lean-types.txt#L1251) · [Kernel](Kernel/statements.txt#L3255) | [Axioms](Kernel/axioms.txt#L299) |
| 300 | [`Oct.Recover.fork_vertex`](Lean/Proofs/OctRecoverVertex.lean#L35) | [Lean](Kernel/lean-types.txt#L1254) · [Kernel](Kernel/statements.txt#L3261) | [Axioms](Kernel/axioms.txt#L300) |

### Targets 301 to 400

| No. | Lean source | Type displays | Lean dependencies |
| ---: | --- | --- | --- |
| 301 | [`Oct.Recover.Shot.clip`](Lean/Proofs/OctRecoverVertex.lean#L55) | [Lean](Kernel/lean-types.txt#L1258) · [Kernel](Kernel/statements.txt#L3269) | [Axioms](Kernel/axioms.txt#L301) |
| 302 | [`Oct.Recover.opposite_arm`](Lean/Proofs/OctOppositeArm.lean#L28) | [Lean](Kernel/lean-types.txt#L1261) · [Kernel](Kernel/statements.txt#L3277) | [Axioms](Kernel/axioms.txt#L302) |
| 303 | [`Oct.Recover.fork_model`](Lean/Proofs/OctOppositeFork.lean#L33) | [Lean](Kernel/lean-types.txt#L1266) · [Kernel](Kernel/statements.txt#L3291) | [Axioms](Kernel/axioms.txt#L303) |
| 304 | [`Oct.Recover.Fork.align`](Lean/Proofs/OctOppositeFork.lean#L52) | [Lean](Kernel/lean-types.txt#L1268) · [Kernel](Kernel/statements.txt#L3297) | [Axioms](Kernel/axioms.txt#L304) |
| 305 | [`Oct.Recover.near_pair`](Lean/Proofs/OctNearPath.lean#L52) | [Lean](Kernel/lean-types.txt#L1270) · [Kernel](Kernel/statements.txt#L3304) | [Axioms](Kernel/axioms.txt#L305) |
| 306 | [`Oct.Recover.contact_bound`](Lean/Proofs/OctNearContact.lean#L13) | [Lean](Kernel/lean-types.txt#L1274) · [Kernel](Kernel/statements.txt#L3315) | [Axioms](Kernel/axioms.txt#L306) |
| 307 | [`Oct.Recover.contact_apart`](Lean/Proofs/OctNearContact.lean#L37) | [Lean](Kernel/lean-types.txt#L1279) · [Kernel](Kernel/statements.txt#L3330) | [Axioms](Kernel/axioms.txt#L307) |
| 308 | [`Oct.Recover.tip_unique`](Lean/Proofs/OctNearFan.lean#L27) | [Lean](Kernel/lean-types.txt#L1284) · [Kernel](Kernel/statements.txt#L3342) | [Axioms](Kernel/axioms.txt#L308) |
| 309 | [`Oct.Recover.tip_fan`](Lean/Proofs/OctNearFan.lean#L40) | [Lean](Kernel/lean-types.txt#L1286) · [Kernel](Kernel/statements.txt#L3349) | [Axioms](Kernel/axioms.txt#L309) |
| 310 | [`Oct.Recover.facing_bound`](Lean/Proofs/OctNearTips.lean#L15) | [Lean](Kernel/lean-types.txt#L1290) · [Kernel](Kernel/statements.txt#L3363) | [Axioms](Kernel/axioms.txt#L310) |
| 311 | [`Oct.Recover.near_perp`](Lean/Proofs/OctNearTips.lean#L25) | [Lean](Kernel/lean-types.txt#L1294) · [Kernel](Kernel/statements.txt#L3374) | [Axioms](Kernel/axioms.txt#L311) |
| 312 | [`Oct.Recover.near_frames`](Lean/Proofs/OctNearAngles.lean#L108) | [Lean](Kernel/lean-types.txt#L1298) · [Kernel](Kernel/statements.txt#L3388) | [Axioms](Kernel/axioms.txt#L312) |
| 313 | [`Oct.Recover.aligned_tips`](Lean/Proofs/OctNearScales.lean#L29) | [Lean](Kernel/lean-types.txt#L1303) · [Kernel](Kernel/statements.txt#L3399) | [Axioms](Kernel/axioms.txt#L313) |
| 314 | [`Oct.Recover.near_ordinary`](Lean/Proofs/OctNearAttachment.lean#L15) | [Lean](Kernel/lean-types.txt#L1309) · [Kernel](Kernel/statements.txt#L3414) | [Axioms](Kernel/axioms.txt#L314) |
| 315 | [`Oct.Recover.compass_line`](Lean/Proofs/OctNearCompass.lean#L24) | [Lean](Kernel/lean-types.txt#L1315) · [Kernel](Kernel/statements.txt#L3436) | [Axioms](Kernel/axioms.txt#L315) |
| 316 | [`Oct.Recover.compass_test`](Lean/Proofs/OctNearCompass.lean#L44) | [Lean](Kernel/lean-types.txt#L1317) · [Kernel](Kernel/statements.txt#L3445) | [Axioms](Kernel/axioms.txt#L316) |
| 317 | [`Oct.Proximity.edge_oriented`](Lean/Proofs/OctProximityDirection.lean#L85) | [Lean](Kernel/lean-types.txt#L1321) · [Kernel](Kernel/statements.txt#L3454) | [Axioms](Kernel/axioms.txt#L317) |
| 318 | [`Oct.Proximity.frame_compass`](Lean/Proofs/OctProximityDirection.lean#L74) | [Lean](Kernel/lean-types.txt#L1327) · [Kernel](Kernel/statements.txt#L3475) | [Axioms](Kernel/axioms.txt#L318) |
| 319 | [`Oct.Proximity.near_vertex`](Lean/Proofs/OctProximityFacing.lean#L35) | [Lean](Kernel/lean-types.txt#L1330) · [Kernel](Kernel/statements.txt#L3486) | [Axioms](Kernel/axioms.txt#L319) |
| 320 | [`Oct.Proximity.continuation`](Lean/Proofs/OctProximityFacing.lean#L52) | [Lean](Kernel/lean-types.txt#L1334) · [Kernel](Kernel/statements.txt#L3499) | [Axioms](Kernel/axioms.txt#L320) |
| 321 | [`Oct.Proximity.node_gap`](Lean/Proofs/OctProximityGap.lean#L69) | [Lean](Kernel/lean-types.txt#L1340) · [Kernel](Kernel/statements.txt#L3517) | [Axioms](Kernel/axioms.txt#L321) |
| 322 | [`Oct.Proximity.subdivided_gap`](Lean/Proofs/OctProximityGap.lean#L77) | [Lean](Kernel/lean-types.txt#L1343) · [Kernel](Kernel/statements.txt#L3523) | [Axioms](Kernel/axioms.txt#L322) |
| 323 | [`Oct.Proximity.directed`](Lean/Proofs/OctProximityLocal.lean#L35) | [Lean](Kernel/lean-types.txt#L1347) · [Kernel](Kernel/statements.txt#L3535) | [Axioms](Kernel/axioms.txt#L323) |
| 324 | [`Oct.Proximity.local_recovery`](Lean/Proofs/OctProximityLocal.lean#L56) | [Lean](Kernel/lean-types.txt#L1351) · [Kernel](Kernel/statements.txt#L3545) | [Axioms](Kernel/axioms.txt#L324) |
| 325 | [`Oct.Proximity.safe_hausdorff`](Lean/Proofs/OctProximityLocal.lean#L62) | [Lean](Kernel/lean-types.txt#L1355) · [Kernel](Kernel/statements.txt#L3553) | [Axioms](Kernel/axioms.txt#L325) |
| 326 | [`Oct.Proximity.locate_hub`](Lean/Proofs/OctProximityLocate.lean#L50) | [Lean](Kernel/lean-types.txt#L1361) · [Kernel](Kernel/statements.txt#L3562) | [Axioms](Kernel/axioms.txt#L326) |
| 327 | [`Oct.Proximity.hub_unique`](Lean/Proofs/OctProximityMatch.lean#L36) | [Lean](Kernel/lean-types.txt#L1366) · [Kernel](Kernel/statements.txt#L3571) | [Axioms](Kernel/axioms.txt#L327) |
| 328 | [`Oct.Proximity.match_hub`](Lean/Proofs/OctProximityMatch.lean#L57) | [Lean](Kernel/lean-types.txt#L1370) · [Kernel](Kernel/statements.txt#L3581) | [Axioms](Kernel/axioms.txt#L328) |
| 329 | [`Oct.Proximity.at_outside`](Lean/Proofs/OctProximityOrient.lean#L46) | [Lean](Kernel/lean-types.txt#L1376) · [Kernel](Kernel/statements.txt#L3597) | [Axioms](Kernel/axioms.txt#L329) |
| 330 | [`Oct.Proximity.facing_price`](Lean/Proofs/OctProximityOuter.lean#L17) | [Lean](Kernel/lean-types.txt#L1382) · [Kernel](Kernel/statements.txt#L3610) | [Axioms](Kernel/axioms.txt#L330) |
| 331 | [`Oct.Proximity.outer_aligned`](Lean/Proofs/OctProximityOuter.lean#L72) | [Lean](Kernel/lean-types.txt#L1388) · [Kernel](Kernel/statements.txt#L3620) | [Axioms](Kernel/axioms.txt#L331) |
| 332 | [`Oct.Proximity.price_match`](Lean/Proofs/OctProximityPrice.lean#L56) | [Lean](Kernel/lean-types.txt#L1394) · [Kernel](Kernel/statements.txt#L3630) | [Axioms](Kernel/axioms.txt#L332) |
| 333 | [`Oct.Proximity.terminal_axis`](Lean/Proofs/OctProximityPrice.lean#L73) | [Lean](Kernel/lean-types.txt#L1400) · [Kernel](Kernel/statements.txt#L3641) | [Axioms](Kernel/axioms.txt#L333) |
| 334 | [`Oct.Proximity.ordinary_tip`](Lean/Proofs/OctProximityScan.lean#L66) | [Lean](Kernel/lean-types.txt#L1407) · [Kernel](Kernel/statements.txt#L3653) | [Axioms](Kernel/axioms.txt#L334) |
| 335 | [`Oct.Proximity.interior`](Lean/Proofs/OctProximityStar.lean#L54) | [Lean](Kernel/lean-types.txt#L1415) · [Kernel](Kernel/statements.txt#L3669) | [Axioms](Kernel/axioms.txt#L335) |
| 336 | [`Oct.Proximity.frame_ball`](Lean/Proofs/OctProximityStar.lean#L37) | [Lean](Kernel/lean-types.txt#L1420) · [Kernel](Kernel/statements.txt#L3680) | [Axioms](Kernel/axioms.txt#L336) |
| 337 | [`Oct.Direct.StrictCost.change_frame`](Lean/Proofs/OctStrictCost.lean#L24) | [Lean](Kernel/lean-types.txt#L1426) · [Kernel](Kernel/statements.txt#L3696) | [Axioms](Kernel/axioms.txt#L337) |
| 338 | [`Oct.Proximity.wide_fit`](Lean/Proofs/OctProximityCost.lean#L22) | [Lean](Kernel/lean-types.txt#L1428) · [Kernel](Kernel/statements.txt#L3701) | [Axioms](Kernel/axioms.txt#L338) |
| 339 | [`Oct.Proximity.wide_price`](Lean/Proofs/OctProximityCost.lean#L51) | [Lean](Kernel/lean-types.txt#L1436) · [Kernel](Kernel/statements.txt#L3717) | [Axioms](Kernel/axioms.txt#L339) |
| 340 | [`Oct.Proximity.no_outer_split`](Lean/Proofs/OctProximityExclude.lean#L18) | [Lean](Kernel/lean-types.txt#L1442) · [Kernel](Kernel/statements.txt#L3729) | [Axioms](Kernel/axioms.txt#L340) |
| 341 | [`Oct.Proximity.gap_sum`](Lean/Proofs/OctProximityGapSum.lean#L38) | [Lean](Kernel/lean-types.txt#L1451) · [Kernel](Kernel/statements.txt#L3744) | [Axioms](Kernel/axioms.txt#L341) |
| 342 | [`Oct.Proximity.no_middle`](Lean/Proofs/OctProximityInterior.lean#L61) | [Lean](Kernel/lean-types.txt#L1460) · [Kernel](Kernel/statements.txt#L3760) | [Axioms](Kernel/axioms.txt#L342) |
| 343 | [`Oct.Proximity.middle_sample`](Lean/Proofs/OctProximitySpan.lean#L61) | [Lean](Kernel/lean-types.txt#L1465) · [Kernel](Kernel/statements.txt#L3772) | [Axioms](Kernel/axioms.txt#L343) |
| 344 | [`Oct.Proximity.fit_directed`](Lean/Proofs/OctProximityStraight.lean#L53) | [Lean](Kernel/lean-types.txt#L1479) · [Kernel](Kernel/statements.txt#L3808) | [Axioms](Kernel/axioms.txt#L344) |
| 345 | [`Oct.Proximity.find_wide`](Lean/Proofs/OctProximitySurvey.lean#L171) | [Lean](Kernel/lean-types.txt#L1485) · [Kernel](Kernel/statements.txt#L3822) | [Axioms](Kernel/axioms.txt#L345) |
| 346 | [`Oct.Proximity.large_frame`](Lean/Proofs/OctProximityWide.lean#L38) | [Lean](Kernel/lean-types.txt#L1490) · [Kernel](Kernel/statements.txt#L3831) | [Axioms](Kernel/axioms.txt#L346) |
| 347 | [`Oct.NearBlocks.part_sharp`](Lean/Proofs/OctNearDiameter.lean#L60) | [Lean](Kernel/lean-types.txt#L1504) · [Kernel](Kernel/statements.txt#L3859) | [Axioms](Kernel/axioms.txt#L347) |
| 348 | [`Oct.NearBlocks.cross_bound`](Lean/Proofs/OctNearCloud.lean#L56) | [Lean](Kernel/lean-types.txt#L1506) · [Kernel](Kernel/statements.txt#L3865) | [Axioms](Kernel/axioms.txt#L348) |
| 349 | [`Oct.NearBlocks.seek_sites`](Lean/Proofs/OctNearBlocks.lean#L12) | [Lean](Kernel/lean-types.txt#L1511) · [Kernel](Kernel/statements.txt#L3877) | [Axioms](Kernel/axioms.txt#L349) |
| 350 | [`Oct.NearBlocks.seek_ink`](Lean/Proofs/OctNearBlocks.lean#L20) | [Lean](Kernel/lean-types.txt#L1514) · [Kernel](Kernel/statements.txt#L3893) | [Axioms](Kernel/axioms.txt#L350) |
| 351 | [`Oct.NearBlocks.small_diam`](Lean/Proofs/OctNearBlocks.lean#L27) | [Lean](Kernel/lean-types.txt#L1517) · [Kernel](Kernel/statements.txt#L3909) | [Axioms](Kernel/axioms.txt#L351) |
| 352 | [`Oct.NearBlocks.near_end`](Lean/Proofs/OctNearEnd.lean#L23) | [Lean](Kernel/lean-types.txt#L1520) · [Kernel](Kernel/statements.txt#L3918) | [Axioms](Kernel/axioms.txt#L352) |
| 353 | [`Oct.NearBlocks.near_site`](Lean/Proofs/OctNearEnd.lean#L52) | [Lean](Kernel/lean-types.txt#L1524) · [Kernel](Kernel/statements.txt#L3928) | [Axioms](Kernel/axioms.txt#L353) |
| 354 | [`Oct.NearBlocks.paired_edge`](Lean/Proofs/OctNearPair.lean#L18) | [Lean](Kernel/lean-types.txt#L1529) · [Kernel](Kernel/statements.txt#L3939) | [Axioms](Kernel/axioms.txt#L354) |
| 355 | [`Oct.NearBlocks.big_part`](Lean/Proofs/OctNearPair.lean#L65) | [Lean](Kernel/lean-types.txt#L1536) · [Kernel](Kernel/statements.txt#L3953) | [Axioms](Kernel/axioms.txt#L355) |
| 356 | [`Oct.NearBlocks.get_survey`](Lean/Proofs/OctNearGlobal.lean#L20) | [Lean](Kernel/lean-types.txt#L1540) · [Kernel](Kernel/statements.txt#L3966) | [Axioms](Kernel/axioms.txt#L356) |
| 357 | [`Oct.NearBlocks.from_nearest`](Lean/Proofs/OctNearGlobal.lean#L40) | [Lean](Kernel/lean-types.txt#L1544) · [Kernel](Kernel/statements.txt#L3974) | [Axioms](Kernel/axioms.txt#L357) |
| 358 | [`Oct.NearBlocks.from_matches`](Lean/Proofs/OctNearGlobal.lean#L67) | [Lean](Kernel/lean-types.txt#L1549) · [Kernel](Kernel/statements.txt#L3984) | [Axioms](Kernel/axioms.txt#L358) |
| 359 | [`Oct.NearBlocks.linear`](Lean/Proofs/OctNearLinear.lean#L23) | [Lean](Kernel/lean-types.txt#L1555) · [Kernel](Kernel/statements.txt#L3994) | [Axioms](Kernel/axioms.txt#L359) |
| 360 | [`Oct.NearBlocks.match_all`](Lean/Proofs/OctNearAll.lean#L17) | [Lean](Kernel/lean-types.txt#L1560) · [Kernel](Kernel/statements.txt#L4004) | [Axioms](Kernel/axioms.txt#L360) |
| 361 | [`Oct.NearBlocks.all_scales`](Lean/Proofs/OctNearAll.lean#L23) | [Lean](Kernel/lean-types.txt#L1563) · [Kernel](Kernel/statements.txt#L4009) | [Axioms](Kernel/axioms.txt#L361) |
| 362 | [`Oct.NearBlocks.sharp_images`](Lean/Proofs/OctNearSharp.lean#L19) | [Lean](Kernel/lean-types.txt#L1567) · [Kernel](Kernel/statements.txt#L4018) | [Axioms](Kernel/axioms.txt#L362) |
| 363 | [`Oct.Direct.Tie.mix_exchange`](Lean/Proofs/OctStrictMix.lean#L99) | [Lean](Kernel/lean-types.txt#L1571) · [Kernel](Kernel/statements.txt#L4029) | [Axioms](Kernel/axioms.txt#L363) |
| 364 | [`Oct.Direct.Tie.common_exchange`](Lean/Proofs/OctStrictSync.lean#L13) | [Lean](Kernel/lean-types.txt#L1581) · [Kernel](Kernel/statements.txt#L4050) | [Axioms](Kernel/axioms.txt#L364) |
| 365 | [`Oct.Direct.Tie.sync_local`](Lean/Proofs/OctStrictSync.lean#L98) | [Lean](Kernel/lean-types.txt#L1591) · [Kernel](Kernel/statements.txt#L4071) | [Axioms](Kernel/axioms.txt#L365) |
| 366 | [`Oct.Arbor.Skeleton.extend_tie`](Lean/Proofs/OctStrictUniform.lean#L39) | [Lean](Kernel/lean-types.txt#L1600) · [Kernel](Kernel/statements.txt#L4084) | [Axioms](Kernel/axioms.txt#L366) |
| 367 | [`Oct.Arbor.Skeleton.strict_uniform`](Lean/Proofs/OctStrictUniform.lean#L96) | [Lean](Kernel/lean-types.txt#L1604) · [Kernel](Kernel/statements.txt#L4093) | [Axioms](Kernel/axioms.txt#L367) |
| 368 | [`Oct.Arbor.Skeleton.strict_formula`](Lean/Proofs/OctStrictShape.lean#L48) | [Lean](Kernel/lean-types.txt#L1611) · [Kernel](Kernel/statements.txt#L4113) | [Axioms](Kernel/axioms.txt#L368) |
| 369 | [`Oct.Direct.Tie.strict_diagonal`](Lean/Proofs/OctStrictCross.lean#L14) | [Lean](Kernel/lean-types.txt#L1620) · [Kernel](Kernel/statements.txt#L4136) | [Axioms](Kernel/axioms.txt#L369) |
| 370 | [`Oct.Direct.Tie.strict_move`](Lean/Proofs/OctStrictCross.lean#L63) | [Lean](Kernel/lean-types.txt#L1623) · [Kernel](Kernel/statements.txt#L4148) | [Axioms](Kernel/axioms.txt#L370) |
| 371 | [`Oct.Direct.Tie.strong_neighbor`](Lean/Proofs/OctStrictNeighbor.lean#L68) | [Lean](Kernel/lean-types.txt#L1625) · [Kernel](Kernel/statements.txt#L4160) | [Axioms](Kernel/axioms.txt#L371) |
| 372 | [`Oct.Direct.Tie.strong_tripod`](Lean/Proofs/OctStrictStar.lean#L34) | [Lean](Kernel/lean-types.txt#L1629) · [Kernel](Kernel/statements.txt#L4176) | [Axioms](Kernel/axioms.txt#L372) |
| 373 | [`Oct.Direct.Tie.Base.size`](Lean/Proofs/OctStrictBase.lean#L89) | [Lean](Kernel/lean-types.txt#L1638) · [Kernel](Kernel/statements.txt#L4194) | [Axioms](Kernel/axioms.txt#L373) |
| 374 | [`Oct.Direct.Tie.Base.star`](Lean/Proofs/OctStrictFees.lean#L80) | [Lean](Kernel/lean-types.txt#L1640) · [Kernel](Kernel/statements.txt#L4200) | [Axioms](Kernel/axioms.txt#L374) |
| 375 | [`Oct.Direct.Tie.Base.no_two`](Lean/Proofs/OctStrictFees.lean#L98) | [Lean](Kernel/lean-types.txt#L1642) · [Kernel](Kernel/statements.txt#L4206) | [Axioms](Kernel/axioms.txt#L375) |
| 376 | [`Oct.Direct.Tie.beyond_near`](Lean/Proofs/OctStrictNearby.lean#L45) | [Lean](Kernel/lean-types.txt#L1645) · [Kernel](Kernel/statements.txt#L4213) | [Axioms](Kernel/axioms.txt#L376) |
| 377 | [`Oct.Direct.Tie.sides_near`](Lean/Proofs/OctStrictNearby.lean#L72) | [Lean](Kernel/lean-types.txt#L1648) · [Kernel](Kernel/statements.txt#L4220) | [Axioms](Kernel/axioms.txt#L377) |
| 378 | [`Oct.Direct.Tie.tie_formula`](Lean/Proofs/OctStrictTri.lean#L30) | [Lean](Kernel/lean-types.txt#L1652) · [Kernel](Kernel/statements.txt#L4230) | [Axioms](Kernel/axioms.txt#L378) |
| 379 | [`Oct.Direct.Tie.tie_full`](Lean/Proofs/OctStrictTri.lean#L47) | [Lean](Kernel/lean-types.txt#L1663) · [Kernel](Kernel/statements.txt#L4254) | [Axioms](Kernel/axioms.txt#L379) |
| 380 | [`Oct.Direct.Tie.Reduced.isolated`](Lean/Proofs/OctStrictSelection.lean#L32) | [Lean](Kernel/lean-types.txt#L1666) · [Kernel](Kernel/statements.txt#L4260) | [Axioms](Kernel/axioms.txt#L380) |
| 381 | [`Oct.Direct.Tie.local_selection`](Lean/Proofs/OctStrictSelection.lean#L89) | [Lean](Kernel/lean-types.txt#L1669) · [Kernel](Kernel/statements.txt#L4267) | [Axioms](Kernel/axioms.txt#L381) |
| 382 | [`Oct.Proximity.axis_same`](Lean/Proofs/OctProximitySharp.lean#L22) | [Lean](Kernel/lean-types.txt#L1673) · [Kernel](Kernel/statements.txt#L4273) | [Axioms](Kernel/axioms.txt#L382) |
| 383 | [`Oct.Proximity.tight_fit`](Lean/Proofs/OctProximitySharp.lean#L40) | [Lean](Kernel/lean-types.txt#L1680) · [Kernel](Kernel/statements.txt#L4288) | [Axioms](Kernel/axioms.txt#L383) |
| 384 | [`Oct.Proximity.sharp_local`](Lean/Proofs/OctProximitySharp.lean#L79) | [Lean](Kernel/lean-types.txt#L1693) · [Kernel](Kernel/statements.txt#L4313) | [Axioms](Kernel/axioms.txt#L384) |
| 385 | [`Oct.Proximity.sharp_hausdorff`](Lean/Proofs/OctProximitySharp.lean#L85) | [Lean](Kernel/lean-types.txt#L1697) · [Kernel](Kernel/statements.txt#L4322) | [Axioms](Kernel/axioms.txt#L385) |
| 386 | [`Oct.Proximity.terminal_step`](Lean/Proofs/OctProximitySharpLocal.lean#L18) | [Lean](Kernel/lean-types.txt#L1703) · [Kernel](Kernel/statements.txt#L4332) | [Axioms](Kernel/axioms.txt#L386) |
| 387 | [`Oct.Proximity.firm_directed`](Lean/Proofs/OctProximitySharpLocal.lean#L23) | [Lean](Kernel/lean-types.txt#L1706) · [Kernel](Kernel/statements.txt#L4340) | [Axioms](Kernel/axioms.txt#L387) |
| 388 | [`Oct.Proximity.firm_local`](Lean/Proofs/OctProximitySharpLocal.lean#L42) | [Lean](Kernel/lean-types.txt#L1710) · [Kernel](Kernel/statements.txt#L4350) | [Axioms](Kernel/axioms.txt#L388) |
| 389 | [`Oct.Proximity.firm_hausdorff`](Lean/Proofs/OctProximitySharpLocal.lean#L48) | [Lean](Kernel/lean-types.txt#L1714) · [Kernel](Kernel/statements.txt#L4358) | [Axioms](Kernel/axioms.txt#L389) |
| 390 | [`Oct.Proximity.survey_hub`](Lean/Proofs/OctProximityLinearSurvey.lean#L178) | [Lean](Kernel/lean-types.txt#L1720) · [Kernel](Kernel/statements.txt#L4367) | [Axioms](Kernel/axioms.txt#L390) |
| 391 | [`Oct.Proximity.survey_gap`](Lean/Proofs/OctProximityLinearFit.lean#L227) | [Lean](Kernel/lean-types.txt#L1726) · [Kernel](Kernel/statements.txt#L4382) | [Axioms](Kernel/axioms.txt#L391) |
| 392 | [`Oct.Proximity.survey_frame`](Lean/Proofs/OctProximityLinearFrame.lean#L167) | [Lean](Kernel/lean-types.txt#L1735) · [Kernel](Kernel/statements.txt#L4402) | [Axioms](Kernel/axioms.txt#L392) |
| 393 | [`Oct.NearBlocks.close_site`](Lean/Proofs/OctProximityLinearEnd.lean#L45) | [Lean](Kernel/lean-types.txt#L1748) · [Kernel](Kernel/statements.txt#L4431) | [Axioms](Kernel/axioms.txt#L393) |
| 394 | [`Oct.NearBlocks.linear_part`](Lean/Proofs/OctProximityLinearEnd.lean#L69) | [Lean](Kernel/lean-types.txt#L1750) · [Kernel](Kernel/statements.txt#L4440) | [Axioms](Kernel/axioms.txt#L394) |
| 395 | [`Oct.NearBlocks.survey_bound`](Lean/Proofs/OctProximityLinear.lean#L39) | [Lean](Kernel/lean-types.txt#L1756) · [Kernel](Kernel/statements.txt#L4453) | [Axioms](Kernel/axioms.txt#L395) |
| 396 | [`Oct.NearBlocks.all_linear`](Lean/Proofs/OctProximityLinear.lean#L46) | [Lean](Kernel/lean-types.txt#L1761) · [Kernel](Kernel/statements.txt#L4463) | [Axioms](Kernel/axioms.txt#L396) |
| 397 | [`Oct.NearBlocks.linear_images`](Lean/Proofs/OctProximityLinear.lean#L83) | [Lean](Kernel/lean-types.txt#L1765) · [Kernel](Kernel/statements.txt#L4472) | [Axioms](Kernel/axioms.txt#L397) |
| 398 | [`Oct.Firm.match_block`](Lean/Proofs/OctFirmMatch.lean#L100) | [Lean](Kernel/lean-types.txt#L1769) · [Kernel](Kernel/statements.txt#L4483) | [Axioms](Kernel/axioms.txt#L398) |
| 399 | [`Oct.Firm.Fit.local_data`](Lean/Proofs/OctFirmBasics.lean#L97) | [Lean](Kernel/lean-types.txt#L1774) · [Kernel](Kernel/statements.txt#L4496) | [Axioms](Kernel/axioms.txt#L399) |
| 400 | [`Oct.Firm.Fit.leaf_left`](Lean/Proofs/OctFirm.lean#L82) | [Lean](Kernel/lean-types.txt#L1780) · [Kernel](Kernel/statements.txt#L4533) | [Axioms](Kernel/axioms.txt#L400) |

### Targets 401 to 500

| No. | Lean source | Type displays | Lean dependencies |
| ---: | --- | --- | --- |
| 401 | [`Oct.Firm.count_pair`](Lean/Proofs/OctCount.lean#L50) | [Lean](Kernel/lean-types.txt#L1787) · [Kernel](Kernel/statements.txt#L4545) | [Axioms](Kernel/axioms.txt#L401) |
| 402 | [`Oct.LocalBound.monotone_cap`](Lean/Proofs/OctLocalCap.lean#L23) | [Lean](Kernel/lean-types.txt#L1791) · [Kernel](Kernel/statements.txt#L4558) | [Axioms](Kernel/axioms.txt#L402) |
| 403 | [`Oct.LocalBound.price_first`](Lean/Proofs/OctLocalRays.lean#L24) | [Lean](Kernel/lean-types.txt#L1792) · [Kernel](Kernel/statements.txt#L4560) | [Axioms](Kernel/axioms.txt#L403) |
| 404 | [`Oct.LocalBound.price_short`](Lean/Proofs/OctLocalRays.lean#L57) | [Lean](Kernel/lean-types.txt#L1794) · [Kernel](Kernel/statements.txt#L4566) | [Axioms](Kernel/axioms.txt#L404) |
| 405 | [`Oct.LocalBound.price_joint`](Lean/Proofs/OctLocalRays.lean#L89) | [Lean](Kernel/lean-types.txt#L1796) · [Kernel](Kernel/statements.txt#L4572) | [Axioms](Kernel/axioms.txt#L405) |
| 406 | [`Oct.LocalBound.price_end15`](Lean/Proofs/OctLocalCosts.lean#L24) | [Lean](Kernel/lean-types.txt#L1798) · [Kernel](Kernel/statements.txt#L4578) | [Axioms](Kernel/axioms.txt#L406) |
| 407 | [`Oct.LocalBound.price_end24`](Lean/Proofs/OctLocalCosts.lean#L93) | [Lean](Kernel/lean-types.txt#L1803) · [Kernel](Kernel/statements.txt#L4587) | [Axioms](Kernel/axioms.txt#L407) |
| 408 | [`Oct.LocalBound.price_end25`](Lean/Proofs/OctLocalCosts.lean#L58) | [Lean](Kernel/lean-types.txt#L1807) · [Kernel](Kernel/statements.txt#L4594) | [Axioms](Kernel/axioms.txt#L408) |
| 409 | [`Oct.LocalBound.price_end21`](Lean/Proofs/OctLocalCosts.lean#L127) | [Lean](Kernel/lean-types.txt#L1811) · [Kernel](Kernel/statements.txt#L4601) | [Axioms](Kernel/axioms.txt#L409) |
| 410 | [`Oct.LocalBound.price_free`](Lean/Proofs/OctLocalCosts.lean#L161) | [Lean](Kernel/lean-types.txt#L1815) · [Kernel](Kernel/statements.txt#L4608) | [Axioms](Kernel/axioms.txt#L410) |
| 411 | [`Oct.LocalBound.paired_name`](Lean/Proofs/OctLocalElbow.lean#L62) | [Lean](Kernel/lean-types.txt#L1818) · [Kernel](Kernel/statements.txt#L4614) | [Axioms](Kernel/axioms.txt#L411) |
| 412 | [`Oct.LocalBound.joint_scale`](Lean/Proofs/OctLocalElbow.lean#L46) | [Lean](Kernel/lean-types.txt#L1825) · [Kernel](Kernel/statements.txt#L4628) | [Axioms](Kernel/axioms.txt#L412) |
| 413 | [`Oct.LocalBound.at_shared`](Lean/Proofs/OctLocalStop.lean#L59) | [Lean](Kernel/lean-types.txt#L1830) · [Kernel](Kernel/statements.txt#L4638) | [Axioms](Kernel/axioms.txt#L413) |
| 414 | [`Oct.LocalBound.degree_test`](Lean/Proofs/OctLocalDegree.lean#L20) | [Lean](Kernel/lean-types.txt#L1839) · [Kernel](Kernel/statements.txt#L4656) | [Axioms](Kernel/axioms.txt#L414) |
| 415 | [`Oct.LocalBound.degree_on`](Lean/Proofs/OctLocalDegree.lean#L71) | [Lean](Kernel/lean-types.txt#L1845) · [Kernel](Kernel/statements.txt#L4670) | [Axioms](Kernel/axioms.txt#L415) |
| 416 | [`Oct.LocalBound.sharp_directed`](Lean/Proofs/OctLocalSharp.lean#L39) | [Lean](Kernel/lean-types.txt#L1853) · [Kernel](Kernel/statements.txt#L4687) | [Axioms](Kernel/axioms.txt#L416) |
| 417 | [`Oct.LocalBound.sharp_local`](Lean/Proofs/OctLocalSharp.lean#L51) | [Lean](Kernel/lean-types.txt#L1858) · [Kernel](Kernel/statements.txt#L4700) | [Axioms](Kernel/axioms.txt#L417) |
| 418 | [`Oct.LocalBound.sharp_hausdorff`](Lean/Proofs/OctLocalSharp.lean#L60) | [Lean](Kernel/lean-types.txt#L1863) · [Kernel](Kernel/statements.txt#L4710) | [Axioms](Kernel/axioms.txt#L418) |
| 419 | [`Oct.LocalBound.intrinsic`](Lean/Proofs/OctLocalImages.lean#L32) | [Lean](Kernel/lean-types.txt#L1869) · [Kernel](Kernel/statements.txt#L4722) | [Axioms](Kernel/axioms.txt#L419) |
| 420 | [`Oct.LocalBound.local_images`](Lean/Proofs/OctLocalImages.lean#L90) | [Lean](Kernel/lean-types.txt#L1871) · [Kernel](Kernel/statements.txt#L4727) | [Axioms](Kernel/axioms.txt#L420) |
| 421 | [`Oct.LocalBound.global_images`](Lean/Proofs/OctLocalImages.lean#L98) | [Lean](Kernel/lean-types.txt#L1875) · [Kernel](Kernel/statements.txt#L4735) | [Axioms](Kernel/axioms.txt#L421) |
| 422 | [`Oct.Example.rod_control`](Lean/Proofs/OctExampleTube.lean#L74) | [Lean](Kernel/lean-types.txt#L1878) · [Kernel](Kernel/statements.txt#L4742) | [Axioms](Kernel/axioms.txt#L422) |
| 423 | [`Oct.Example.build_ok`](Lean/Proofs/OctExampleData.lean#L54) | [Lean](Kernel/lean-types.txt#L1884) · [Kernel](Kernel/statements.txt#L4758) | [Axioms](Kernel/axioms.txt#L423) |
| 424 | [`Oct.Example.compare_sound`](Lean/Proofs/OctExampleCover.lean#L89) | [Lean](Kernel/lean-types.txt#L1889) · [Kernel](Kernel/statements.txt#L4771) | [Axioms](Kernel/axioms.txt#L424) |
| 425 | [`Oct.Example.saturate`](Lean/Proofs/OctExampleSharp.lean#L85) | [Lean](Kernel/lean-types.txt#L1892) · [Kernel](Kernel/statements.txt#L4778) | [Axioms](Kernel/axioms.txt#L425) |
| 426 | [`Oct.Example.attaining`](Lean/Proofs/OctExample.lean#L44) | [Lean](Kernel/lean-types.txt#L1900) · [Kernel](Kernel/statements.txt#L4789) | [Axioms](Kernel/axioms.txt#L426) |
| 427 | [`Oct.LocalBound.eligible_of_layout`](Lean/Proofs/OctLocalOptimal.lean#L21) | [Lean](Kernel/lean-types.txt#L1910) · [Kernel](Kernel/statements.txt#L4813) | [Axioms](Kernel/axioms.txt#L427) |
| 428 | [`Oct.LocalBound.realizes`](Lean/Proofs/OctLocalOptimal.lean#L35) | [Lean](Kernel/lean-types.txt#L1913) · [Kernel](Kernel/statements.txt#L4818) | [Axioms](Kernel/axioms.txt#L428) |
| 429 | [`Oct.LocalBound.optimal`](Lean/Proofs/OctLocalOptimal.lean#L63) | [Lean](Kernel/lean-types.txt#L1917) · [Kernel](Kernel/statements.txt#L4833) | [Axioms](Kernel/axioms.txt#L429) |
| 430 | [`Oct.LocalBound.Aligned.cover`](Lean/Proofs/OctAligned.lean#L36) | [Lean](Kernel/lean-types.txt#L1918) · [Kernel](Kernel/statements.txt#L4838) | [Axioms](Kernel/axioms.txt#L430) |
| 431 | [`Oct.LocalBound.forward`](Lean/Proofs/OctAlignedLipschitz.lean#L62) | [Lean](Kernel/lean-types.txt#L1920) · [Kernel](Kernel/statements.txt#L4844) | [Axioms](Kernel/axioms.txt#L431) |
| 432 | [`Oct.LocalBound.named_bijection`](Lean/Proofs/OctAlignedPair.lean#L63) | [Lean](Kernel/lean-types.txt#L1925) · [Kernel](Kernel/statements.txt#L4853) | [Axioms](Kernel/axioms.txt#L432) |
| 433 | [`Oct.LocalBound.same_count`](Lean/Proofs/OctAlignedPair.lean#L94) | [Lean](Kernel/lean-types.txt#L1935) · [Kernel](Kernel/statements.txt#L4870) | [Axioms](Kernel/axioms.txt#L433) |
| 434 | [`Oct.LocalBound.Window.comparison`](Lean/Proofs/OctAlignedWindow.lean#L79) | [Lean](Kernel/lean-types.txt#L1939) · [Kernel](Kernel/statements.txt#L4878) | [Axioms](Kernel/axioms.txt#L434) |
| 435 | [`Oct.LocalBound.min_card`](Lean/Proofs/OctAlignedMinimum.lean#L28) | [Lean](Kernel/lean-types.txt#L1944) · [Kernel](Kernel/statements.txt#L4886) | [Axioms](Kernel/axioms.txt#L435) |
| 436 | [`Oct.LocalBound.first_order`](Lean/Proofs/OctAlignedMinimum.lean#L51) | [Lean](Kernel/lean-types.txt#L1948) · [Kernel](Kernel/statements.txt#L4896) | [Axioms](Kernel/axioms.txt#L436) |
| 437 | [`Oct.LocalBound.image_gap`](Lean/Proofs/OctAlignedGap.lean#L34) | [Lean](Kernel/lean-types.txt#L1949) · [Kernel](Kernel/statements.txt#L4901) | [Axioms](Kernel/axioms.txt#L437) |
| 438 | [`Oct.LocalBound.retain_blocks`](Lean/Proofs/OctAlignedGap.lean#L42) | [Lean](Kernel/lean-types.txt#L1952) · [Kernel](Kernel/statements.txt#L4913) | [Axioms](Kernel/axioms.txt#L438) |
| 439 | [`Oct.LocalBound.best_exists`](Lean/Proofs/OctRecoveryOrder.lean#L51) | [Lean](Kernel/lean-types.txt#L1964) · [Kernel](Kernel/statements.txt#L4933) | [Axioms](Kernel/axioms.txt#L439) |
| 440 | [`Oct.LocalBound.linear_order`](Lean/Proofs/OctRecoveryOrder.lean#L57) | [Lean](Kernel/lean-types.txt#L1965) · [Kernel](Kernel/statements.txt#L4939) | [Axioms](Kernel/axioms.txt#L440) |
| 441 | [`Oct.GridProof.examples`](Lean/Proofs/OctGridLower.lean#L25) | [Lean](Kernel/lean-types.txt#L1967) · [Kernel](Kernel/statements.txt#L4944) | [Axioms](Kernel/axioms.txt#L441) |
| 442 | [`Oct.GridProof.witnesses`](Lean/Proofs/OctGridLower.lean#L48) | [Lean](Kernel/lean-types.txt#L1977) · [Kernel](Kernel/statements.txt#L4972) | [Axioms](Kernel/axioms.txt#L442) |
| 443 | [`Oct.GridProof.lower`](Lean/Proofs/OctGridLower.lean#L75) | [Lean](Kernel/lean-types.txt#L1987) · [Kernel](Kernel/statements.txt#L5003) | [Axioms](Kernel/axioms.txt#L443) |
| 444 | [`Oct.Proximity.lone_hub`](Lean/Proofs/OctOneSidedProbe.lean#L101) | [Lean](Kernel/lean-types.txt#L1996) · [Kernel](Kernel/statements.txt#L5014) | [Axioms](Kernel/axioms.txt#L444) |
| 445 | [`Oct.Proximity.hub_count`](Lean/Proofs/OctOneSidedCount.lean#L62) | [Lean](Kernel/lean-types.txt#L2001) · [Kernel](Kernel/statements.txt#L5024) | [Axioms](Kernel/axioms.txt#L445) |
| 446 | [`Oct.Proximity.cannot_drop`](Lean/Proofs/OctOneSided.lean#L51) | [Lean](Kernel/lean-types.txt#L2003) · [Kernel](Kernel/statements.txt#L5030) | [Axioms](Kernel/axioms.txt#L446) |
| 447 | [`Oct.Proximity.second_room`](Lean/Proofs/OctOneSided.lean#L58) | [Lean](Kernel/lean-types.txt#L2007) · [Kernel](Kernel/statements.txt#L5038) | [Axioms](Kernel/axioms.txt#L447) |
| 448 | [`Oct.Proximity.one_sided`](Lean/Proofs/OctOneSided.lean#L79) | [Lean](Kernel/lean-types.txt#L2011) · [Kernel](Kernel/statements.txt#L5047) | [Axioms](Kernel/axioms.txt#L448) |
| 449 | [`Oct.LocalBound.resolved_order`](Lean/Proofs/OctOneSidedImages.lean#L30) | [Lean](Kernel/lean-types.txt#L2018) · [Kernel](Kernel/statements.txt#L5056) | [Axioms](Kernel/axioms.txt#L449) |
| 450 | [`Oct.LocalBound.automatic_window`](Lean/Proofs/OctOneSidedImages.lean#L46) | [Lean](Kernel/lean-types.txt#L2022) · [Kernel](Kernel/statements.txt#L5065) | [Axioms](Kernel/axioms.txt#L450) |
| 451 | [`Oct.LocalBound.one_input`](Lean/Proofs/OctOneSidedImages.lean#L58) | [Lean](Kernel/lean-types.txt#L2027) · [Kernel](Kernel/statements.txt#L5076) | [Axioms](Kernel/axioms.txt#L451) |
| 452 | [`Oct.Example.one_hit`](Lean/Proofs/OctLocalChainExact.lean#L31) | [Lean](Kernel/lean-types.txt#L2033) · [Kernel](Kernel/statements.txt#L5093) | [Axioms](Kernel/axioms.txt#L452) |
| 453 | [`Oct.Example.add_spine`](Lean/Proofs/OctLocalChainExact.lean#L54) | [Lean](Kernel/lean-types.txt#L2034) · [Kernel](Kernel/statements.txt#L5095) | [Axioms](Kernel/axioms.txt#L453) |
| 454 | [`Oct.Example.exact_attaining`](Lean/Proofs/OctLocalChainExact.lean#L89) | [Lean](Kernel/lean-types.txt#L2036) · [Kernel](Kernel/statements.txt#L5102) | [Axioms](Kernel/axioms.txt#L454) |
| 455 | [`Oct.GridProof.pad_to`](Lean/Proofs/OctGridPad.lean#L104) | [Lean](Kernel/lean-types.txt#L2046) · [Kernel](Kernel/statements.txt#L5127) | [Axioms](Kernel/axioms.txt#L455) |
| 456 | [`Oct.GridProof.exact_area`](Lean/Proofs/OctGridEqual.lean#L64) | [Lean](Kernel/lean-types.txt#L2053) · [Kernel](Kernel/statements.txt#L5145) | [Axioms](Kernel/axioms.txt#L456) |
| 457 | [`Oct.GridProof.exact_witnesses`](Lean/Proofs/OctGridExact.lean#L27) | [Lean](Kernel/lean-types.txt#L2061) · [Kernel](Kernel/statements.txt#L5174) | [Axioms](Kernel/axioms.txt#L457) |
| 458 | [`Oct.GridProof.exact_lower`](Lean/Proofs/OctGridExact.lean#L59) | [Lean](Kernel/lean-types.txt#L2072) · [Kernel](Kernel/statements.txt#L5203) | [Axioms](Kernel/axioms.txt#L458) |
| 459 | [`Oct.GridProof.exact_linear`](Lean/Proofs/OctGridExact.lean#L67) | [Lean](Kernel/lean-types.txt#L2081) · [Kernel](Kernel/statements.txt#L5214) | [Axioms](Kernel/axioms.txt#L459) |
| 460 | [`Oct.LocalBound.fixed_witness`](Lean/Proofs/OctFixedRecovery.lean#L43) | [Lean](Kernel/lean-types.txt#L2090) · [Kernel](Kernel/statements.txt#L5225) | [Axioms](Kernel/axioms.txt#L460) |
| 461 | [`Oct.LocalBound.fixed_local_least`](Lean/Proofs/OctFixedRecovery.lean#L55) | [Lean](Kernel/lean-types.txt#L2098) · [Kernel](Kernel/statements.txt#L5245) | [Axioms](Kernel/axioms.txt#L461) |
| 462 | [`Oct.LocalBound.fixed_global_least`](Lean/Proofs/OctFixedRecovery.lean#L77) | [Lean](Kernel/lean-types.txt#L2100) · [Kernel](Kernel/statements.txt#L5251) | [Axioms](Kernel/axioms.txt#L462) |
| 463 | [`Oct.LocalBound.fixed_linear`](Lean/Proofs/OctFixedRecovery.lean#L91) | [Lean](Kernel/lean-types.txt#L2102) · [Kernel](Kernel/statements.txt#L5257) | [Axioms](Kernel/axioms.txt#L463) |
| 464 | [`Oct.Narrow.short_cluster`](Lean/Proofs/OctNarrowStrip.lean#L86) | [Lean](Kernel/lean-types.txt#L2105) · [Kernel](Kernel/statements.txt#L5264) | [Axioms](Kernel/axioms.txt#L464) |
| 465 | [`Oct.Narrow.survey_rod`](Lean/Proofs/OctNarrowProbe.lean#L27) | [Lean](Kernel/lean-types.txt#L2108) · [Kernel](Kernel/statements.txt#L5272) | [Axioms](Kernel/axioms.txt#L465) |
| 466 | [`Oct.Narrow.rod_hub`](Lean/Proofs/OctNarrowHub.lean#L158) | [Lean](Kernel/lean-types.txt#L2112) · [Kernel](Kernel/statements.txt#L5282) | [Axioms](Kernel/axioms.txt#L466) |
| 467 | [`Oct.Narrow.rod_frame`](Lean/Proofs/OctNarrowMatch.lean#L167) | [Lean](Kernel/lean-types.txt#L2117) · [Kernel](Kernel/statements.txt#L5297) | [Axioms](Kernel/axioms.txt#L467) |
| 468 | [`Oct.Narrow.rod_terminal`](Lean/Proofs/OctNarrowRecovery.lean#L18) | [Lean](Kernel/lean-types.txt#L2130) · [Kernel](Kernel/statements.txt#L5326) | [Axioms](Kernel/axioms.txt#L468) |
| 469 | [`Oct.Narrow.narrow_all`](Lean/Proofs/OctNarrowRecovery.lean#L57) | [Lean](Kernel/lean-types.txt#L2135) · [Kernel](Kernel/statements.txt#L5337) | [Axioms](Kernel/axioms.txt#L469) |
| 470 | [`Oct.Narrow.narrow_images`](Lean/Proofs/OctNarrowRecovery.lean#L107) | [Lean](Kernel/lean-types.txt#L2139) · [Kernel](Kernel/statements.txt#L5346) | [Axioms](Kernel/axioms.txt#L470) |
| 471 | [`Oct.LocalBound.narrow_valid`](Lean/Proofs/OctFixedRates.lean#L22) | [Lean](Kernel/lean-types.txt#L2143) · [Kernel](Kernel/statements.txt#L5357) | [Axioms](Kernel/axioms.txt#L471) |
| 472 | [`Oct.LocalBound.narrow_rate`](Lean/Proofs/OctFixedRates.lean#L30) | [Lean](Kernel/lean-types.txt#L2144) · [Kernel](Kernel/statements.txt#L5361) | [Axioms](Kernel/axioms.txt#L472) |
| 473 | [`Oct.GridProof.fine_shift`](Lean/Proofs/OctFineModelShift.lean#L48) | [Lean](Kernel/lean-types.txt#L2147) · [Kernel](Kernel/statements.txt#L5368) | [Axioms](Kernel/axioms.txt#L473) |
| 474 | [`Oct.GridProof.fine_pick`](Lean/Proofs/OctFineModelShift.lean#L57) | [Lean](Kernel/lean-types.txt#L2154) · [Kernel](Kernel/statements.txt#L5381) | [Axioms](Kernel/axioms.txt#L474) |
| 475 | [`Oct.GridProof.fine_cost`](Lean/Proofs/OctFineModelCost.lean#L95) | [Lean](Kernel/lean-types.txt#L2161) · [Kernel](Kernel/statements.txt#L5396) | [Axioms](Kernel/axioms.txt#L475) |
| 476 | [`Oct.GridProof.fine_gap`](Lean/Proofs/OctFineModelGap.lean#L48) | [Lean](Kernel/lean-types.txt#L2163) · [Kernel](Kernel/statements.txt#L5403) | [Axioms](Kernel/axioms.txt#L476) |
| 477 | [`Oct.GridProof.pad_one`](Lean/Proofs/OctFineModelPad.lean#L114) | [Lean](Kernel/lean-types.txt#L2165) · [Kernel](Kernel/statements.txt#L5414) | [Axioms](Kernel/axioms.txt#L477) |
| 478 | [`Oct.GridProof.Fine.level_mean`](Lean/Proofs/OctFineMean.lean#L56) | [Lean](Kernel/lean-types.txt#L2167) · [Kernel](Kernel/statements.txt#L5428) | [Axioms](Kernel/axioms.txt#L478) |
| 479 | [`Oct.GridProof.Fine.round_list`](Lean/Proofs/OctFineRound.lean#L56) | [Lean](Kernel/lean-types.txt#L2175) · [Kernel](Kernel/statements.txt#L5443) | [Axioms](Kernel/axioms.txt#L479) |
| 480 | [`Oct.GridProof.Fine.stroke`](Lean/Proofs/OctFineStroke.lean#L31) | [Lean](Kernel/lean-types.txt#L2179) · [Kernel](Kernel/statements.txt#L5456) | [Axioms](Kernel/axioms.txt#L480) |
| 481 | [`Oct.GridProof.Fine.illustrated`](Lean/Proofs/OctFineWire.lean#L76) | [Lean](Kernel/lean-types.txt#L2187) · [Kernel](Kernel/statements.txt#L5470) | [Axioms](Kernel/axioms.txt#L481) |
| 482 | [`Oct.GridProof.Fine.spending`](Lean/Proofs/OctFineSpend.lean#L63) | [Lean](Kernel/lean-types.txt#L2191) · [Kernel](Kernel/statements.txt#L5481) | [Axioms](Kernel/axioms.txt#L482) |
| 483 | [`Oct.GridProof.Fine.center_gap`](Lean/Proofs/OctFineCenters.lean#L64) | [Lean](Kernel/lean-types.txt#L2194) · [Kernel](Kernel/statements.txt#L5491) | [Axioms](Kernel/axioms.txt#L483) |
| 484 | [`Oct.GridProof.Fine.radius`](Lean/Proofs/OctFineRadius.lean#L96) | [Lean](Kernel/lean-types.txt#L2197) · [Kernel](Kernel/statements.txt#L5501) | [Axioms](Kernel/axioms.txt#L484) |
| 485 | [`Oct.GridProof.Fine.network`](Lean/Proofs/OctFineDistances.lean#L31) | [Lean](Kernel/lean-types.txt#L2199) · [Kernel](Kernel/statements.txt#L5507) | [Axioms](Kernel/axioms.txt#L485) |
| 486 | [`Oct.GridProof.Fine.marks`](Lean/Proofs/OctFineDistances.lean#L47) | [Lean](Kernel/lean-types.txt#L2204) · [Kernel](Kernel/statements.txt#L5518) | [Axioms](Kernel/axioms.txt#L486) |
| 487 | [`Oct.GridProof.Fine.exact_budget`](Lean/Proofs/OctFinePadded.lean#L33) | [Lean](Kernel/lean-types.txt#L2208) · [Kernel](Kernel/statements.txt#L5529) | [Axioms](Kernel/axioms.txt#L487) |
| 488 | [`Oct.LocalBound.fine_bound`](Lean/Proofs/OctFineBound.lean#L41) | [Lean](Kernel/lean-types.txt#L2217) · [Kernel](Kernel/statements.txt#L5564) | [Axioms](Kernel/axioms.txt#L488) |
| 489 | [`Oct.LocalBound.grid_slope`](Lean/Proofs/OctFineRecovery.lean#L23) | [Lean](Kernel/lean-types.txt#L2219) · [Kernel](Kernel/statements.txt#L5575) | [Axioms](Kernel/axioms.txt#L489) |
| 490 | [`Oct.LocalBound.fine_strict`](Lean/Proofs/OctFineRecovery.lean#L34) | [Lean](Kernel/lean-types.txt#L2220) · [Kernel](Kernel/statements.txt#L5582) | [Axioms](Kernel/axioms.txt#L490) |
| 491 | [`Oct.LocalBound.shifted_grid_rate`](Lean/Proofs/OctFineRecovery.lean#L44) | [Lean](Kernel/lean-types.txt#L2221) · [Kernel](Kernel/statements.txt#L5588) | [Axioms](Kernel/axioms.txt#L491) |
| 492 | [`Oct.Fill.two`](Lean/Proofs/OctFillPair.lean#L77) | [Lean](Kernel/lean-types.txt#L2224) · [Kernel](Kernel/statements.txt#L5599) | [Axioms](Kernel/axioms.txt#L492) |
| 493 | [`Oct.Fill.small_budget`](Lean/Proofs/OctFillPair.lean#L95) | [Lean](Kernel/lean-types.txt#L2226) · [Kernel](Kernel/statements.txt#L5604) | [Axioms](Kernel/axioms.txt#L493) |
| 494 | [`Oct.LocalBound.same_small`](Lean/Proofs/OctFillBest.lean#L24) | [Lean](Kernel/lean-types.txt#L2227) · [Kernel](Kernel/statements.txt#L5609) | [Axioms](Kernel/axioms.txt#L494) |
| 495 | [`Oct.Narrow.Width.pull`](Lean/Proofs/OctWidthSpan.lean#L21) | [Lean](Kernel/lean-types.txt#L2228) · [Kernel](Kernel/statements.txt#L5614) | [Axioms](Kernel/axioms.txt#L495) |
| 496 | [`Oct.Narrow.Width.extremal`](Lean/Proofs/OctWidthSpan.lean#L39) | [Lean](Kernel/lean-types.txt#L2230) · [Kernel](Kernel/statements.txt#L5620) | [Axioms](Kernel/axioms.txt#L496) |
| 497 | [`Oct.Narrow.Width.block_span`](Lean/Proofs/OctWidthSpan.lean#L68) | [Lean](Kernel/lean-types.txt#L2232) · [Kernel](Kernel/statements.txt#L5632) | [Axioms](Kernel/axioms.txt#L497) |
| 498 | [`Oct.Narrow.Width.thin`](Lean/Proofs/OctWidthTube.lean#L37) | [Lean](Kernel/lean-types.txt#L2234) · [Kernel](Kernel/statements.txt#L5646) | [Axioms](Kernel/axioms.txt#L498) |
| 499 | [`Oct.Narrow.Width.walk_bound`](Lean/Proofs/OctWidthWalk.lean#L26) | [Lean](Kernel/lean-types.txt#L2239) · [Kernel](Kernel/statements.txt#L5660) | [Axioms](Kernel/axioms.txt#L499) |
| 500 | [`Oct.Narrow.Width.survey`](Lean/Proofs/OctWidthCluster.lean#L30) | [Lean](Kernel/lean-types.txt#L2242) · [Kernel](Kernel/statements.txt#L5672) | [Axioms](Kernel/axioms.txt#L500) |

### Targets 501 to 600

| No. | Lean source | Type displays | Lean dependencies |
| ---: | --- | --- | --- |
| 501 | [`Oct.Narrow.Width.cluster_layout`](Lean/Proofs/OctWidthRecovery.lean#L24) | [Lean](Kernel/lean-types.txt#L2247) · [Kernel](Kernel/statements.txt#L5681) | [Axioms](Kernel/axioms.txt#L501) |
| 502 | [`Oct.Narrow.Width.cluster_images`](Lean/Proofs/OctWidthRecovery.lean#L56) | [Lean](Kernel/lean-types.txt#L2256) · [Kernel](Kernel/statements.txt#L5695) | [Axioms](Kernel/axioms.txt#L502) |
| 503 | [`Oct.Narrow.Width.part_interval`](Lean/Proofs/OctWidthShade.lean#L67) | [Lean](Kernel/lean-types.txt#L2262) · [Kernel](Kernel/statements.txt#L5707) | [Axioms](Kernel/axioms.txt#L503) |
| 504 | [`Oct.Narrow.Width.slim`](Lean/Proofs/OctWidthSlim.lean#L24) | [Lean](Kernel/lean-types.txt#L2266) · [Kernel](Kernel/statements.txt#L5720) | [Axioms](Kernel/axioms.txt#L504) |
| 505 | [`Oct.Narrow.Width.wide_or_else`](Lean/Proofs/OctWidthSlim.lean#L57) | [Lean](Kernel/lean-types.txt#L2271) · [Kernel](Kernel/statements.txt#L5733) | [Axioms](Kernel/axioms.txt#L505) |
| 506 | [`Oct.Narrow.Width.budget_tick`](Lean/Proofs/OctWidthTick.lean#L69) | [Lean](Kernel/lean-types.txt#L2275) · [Kernel](Kernel/statements.txt#L5748) | [Axioms](Kernel/axioms.txt#L506) |
| 507 | [`Oct.Narrow.Width.survey_count`](Lean/Proofs/OctWidthCount.lean#L25) | [Lean](Kernel/lean-types.txt#L2279) · [Kernel](Kernel/statements.txt#L5757) | [Axioms](Kernel/axioms.txt#L507) |
| 508 | [`Oct.Recover.Precise.contact_apart`](Lean/Proofs/OctWidthContact.lean#L27) | [Lean](Kernel/lean-types.txt#L2283) · [Kernel](Kernel/statements.txt#L5767) | [Axioms](Kernel/axioms.txt#L508) |
| 509 | [`Oct.Recover.Precise.near_perp`](Lean/Proofs/OctWidthContact.lean#L64) | [Lean](Kernel/lean-types.txt#L2288) · [Kernel](Kernel/statements.txt#L5778) | [Axioms](Kernel/axioms.txt#L509) |
| 510 | [`Oct.Recover.Precise.near_frames`](Lean/Proofs/OctWidthAngles.lean#L107) | [Lean](Kernel/lean-types.txt#L2292) · [Kernel](Kernel/statements.txt#L5792) | [Axioms](Kernel/axioms.txt#L510) |
| 511 | [`Oct.Recover.Precise.near_ordinary`](Lean/Proofs/OctWidthOrdinary.lean#L48) | [Lean](Kernel/lean-types.txt#L2297) · [Kernel](Kernel/statements.txt#L5803) | [Axioms](Kernel/axioms.txt#L511) |
| 512 | [`Oct.Recover.Precise.Example3.build`](Lean/Proofs/OctWidthExample.lean#L35) | [Lean](Kernel/lean-types.txt#L2303) · [Kernel](Kernel/statements.txt#L5825) | [Axioms](Kernel/axioms.txt#L512) |
| 513 | [`Oct.Recover.Precise.Example3.price`](Lean/Proofs/OctWidthExample.lean#L50) | [Lean](Kernel/lean-types.txt#L2308) · [Kernel](Kernel/statements.txt#L5836) | [Axioms](Kernel/axioms.txt#L513) |
| 514 | [`Oct.Recover.Precise.achieves`](Lean/Proofs/OctWidthOptimal.lean#L32) | [Lean](Kernel/lean-types.txt#L2312) · [Kernel](Kernel/statements.txt#L5844) | [Axioms](Kernel/axioms.txt#L514) |
| 515 | [`Oct.Recover.Precise.optimal`](Lean/Proofs/OctWidthOptimal.lean#L47) | [Lean](Kernel/lean-types.txt#L2326) · [Kernel](Kernel/statements.txt#L5883) | [Axioms](Kernel/axioms.txt#L515) |
| 516 | [`Oct.Narrow.Efficient.two_far`](Lean/Proofs/OctEfficientSample.lean#L42) | [Lean](Kernel/lean-types.txt#L2327) · [Kernel](Kernel/statements.txt#L5887) | [Axioms](Kernel/axioms.txt#L516) |
| 517 | [`Oct.Narrow.Efficient.rod_hub`](Lean/Proofs/OctEfficientHub.lean#L132) | [Lean](Kernel/lean-types.txt#L2331) · [Kernel](Kernel/statements.txt#L5896) | [Axioms](Kernel/axioms.txt#L517) |
| 518 | [`Oct.Narrow.Efficient.rod_advance`](Lean/Proofs/OctEfficientAdvance.lean#L49) | [Lean](Kernel/lean-types.txt#L2337) · [Kernel](Kernel/statements.txt#L5912) | [Axioms](Kernel/axioms.txt#L518) |
| 519 | [`Oct.Narrow.Efficient.rod_sample`](Lean/Proofs/OctEfficientFollow.lean#L23) | [Lean](Kernel/lean-types.txt#L2348) · [Kernel](Kernel/statements.txt#L5937) | [Axioms](Kernel/axioms.txt#L519) |
| 520 | [`Oct.Narrow.Efficient.rod_gap`](Lean/Proofs/OctEfficientGap.lean#L23) | [Lean](Kernel/lean-types.txt#L2370) · [Kernel](Kernel/statements.txt#L5996) | [Axioms](Kernel/axioms.txt#L520) |
| 521 | [`Oct.Narrow.Efficient.rod_frame`](Lean/Proofs/OctEfficientMatch.lean#L174) | [Lean](Kernel/lean-types.txt#L2379) · [Kernel](Kernel/statements.txt#L6019) | [Axioms](Kernel/axioms.txt#L521) |
| 522 | [`Oct.Narrow.Efficient.rod_terminal`](Lean/Proofs/OctEfficientTerminal.lean#L48) | [Lean](Kernel/lean-types.txt#L2393) · [Kernel](Kernel/statements.txt#L6047) | [Axioms](Kernel/axioms.txt#L522) |
| 523 | [`Oct.Narrow.Efficient.count_cover`](Lean/Proofs/OctEfficientCount.lean#L28) | [Lean](Kernel/lean-types.txt#L2398) · [Kernel](Kernel/statements.txt#L6057) | [Axioms](Kernel/axioms.txt#L523) |
| 524 | [`Oct.Narrow.Efficient.cluster_cover`](Lean/Proofs/OctEfficientCount.lean#L80) | [Lean](Kernel/lean-types.txt#L2402) · [Kernel](Kernel/statements.txt#L6067) | [Axioms](Kernel/axioms.txt#L524) |
| 525 | [`Oct.Narrow.Efficient.from_count`](Lean/Proofs/OctEfficientRecovery.lean#L56) | [Lean](Kernel/lean-types.txt#L2407) · [Kernel](Kernel/statements.txt#L6076) | [Axioms](Kernel/axioms.txt#L525) |
| 526 | [`Oct.Narrow.Efficient.from_components`](Lean/Proofs/OctEfficientRecovery.lean#L74) | [Lean](Kernel/lean-types.txt#L2413) · [Kernel](Kernel/statements.txt#L6086) | [Axioms](Kernel/axioms.txt#L526) |
| 527 | [`Oct.Narrow.Efficient.efficient`](Lean/Proofs/OctEfficientAll.lean#L50) | [Lean](Kernel/lean-types.txt#L2419) · [Kernel](Kernel/statements.txt#L6098) | [Axioms](Kernel/axioms.txt#L527) |
| 528 | [`Oct.LocalBound.probe_valid`](Lean/Proofs/OctEfficientRate.lean#L23) | [Lean](Kernel/lean-types.txt#L2424) · [Kernel](Kernel/statements.txt#L6110) | [Axioms](Kernel/axioms.txt#L528) |
| 529 | [`Oct.LocalBound.probe_rate`](Lean/Proofs/OctEfficientRate.lean#L32) | [Lean](Kernel/lean-types.txt#L2425) · [Kernel](Kernel/statements.txt#L6118) | [Axioms](Kernel/axioms.txt#L529) |
| 530 | [`Oct.LocalBound.cluster_rate`](Lean/Proofs/OctEfficientRate.lean#L40) | [Lean](Kernel/lean-types.txt#L2429) · [Kernel](Kernel/statements.txt#L6132) | [Axioms](Kernel/axioms.txt#L530) |
| 531 | [`Oct.Fill.lone_pair`](Lean/Proofs/OctFillLone.lean#L52) | [Lean](Kernel/lean-types.txt#L2435) · [Kernel](Kernel/statements.txt#L6142) | [Axioms](Kernel/axioms.txt#L531) |
| 532 | [`Oct.Fill.Loop.no_outlet`](Lean/Proofs/OctFillLoop.lean#L54) | [Lean](Kernel/lean-types.txt#L2439) · [Kernel](Kernel/statements.txt#L6152) | [Axioms](Kernel/axioms.txt#L532) |
| 533 | [`Oct.Fill.Loop.no_small_extra`](Lean/Proofs/OctFillLoopRigid.lean#L66) | [Lean](Kernel/lean-types.txt#L2441) · [Kernel](Kernel/statements.txt#L6167) | [Axioms](Kernel/axioms.txt#L533) |
| 534 | [`Oct.Fill.Loop.lone_tail`](Lean/Proofs/OctFillLoopRelease.lean#L33) | [Lean](Kernel/lean-types.txt#L2448) · [Kernel](Kernel/statements.txt#L6185) | [Axioms](Kernel/axioms.txt#L534) |
| 535 | [`Oct.Fill.Loop.must_meet`](Lean/Proofs/OctFillLoopResult.lean#L25) | [Lean](Kernel/lean-types.txt#L2452) · [Kernel](Kernel/statements.txt#L6196) | [Axioms](Kernel/axioms.txt#L535) |
| 536 | [`Oct.Fill.Loop.cannot_insert`](Lean/Proofs/OctFillLoopResult.lean#L41) | [Lean](Kernel/lean-types.txt#L2455) · [Kernel](Kernel/statements.txt#L6203) | [Axioms](Kernel/axioms.txt#L536) |
| 537 | [`Oct.Fill.Loop.obstruction_and_release`](Lean/Proofs/OctFillLoopResult.lean#L78) | [Lean](Kernel/lean-types.txt#L2461) · [Kernel](Kernel/statements.txt#L6216) | [Axioms](Kernel/axioms.txt#L537) |
| 538 | [`Oct.Fill.transfer_approx`](Lean/Proofs/OctFillLimit.lean#L24) | [Lean](Kernel/lean-types.txt#L2471) · [Kernel](Kernel/statements.txt#L6237) | [Axioms](Kernel/axioms.txt#L538) |
| 539 | [`Oct.Fill.exact_vs_budget`](Lean/Proofs/OctFillLimit.lean#L52) | [Lean](Kernel/lean-types.txt#L2476) · [Kernel](Kernel/statements.txt#L6246) | [Axioms](Kernel/axioms.txt#L539) |
| 540 | [`Oct.Fill.radial_padding`](Lean/Proofs/OctFillRadial.lean#L38) | [Lean](Kernel/lean-types.txt#L2481) · [Kernel](Kernel/statements.txt#L6254) | [Axioms](Kernel/axioms.txt#L540) |
| 541 | [`Oct.Fill.one_extra`](Lean/Proofs/OctFillRadial.lean#L78) | [Lean](Kernel/lean-types.txt#L2484) · [Kernel](Kernel/statements.txt#L6261) | [Axioms](Kernel/axioms.txt#L541) |
| 542 | [`Oct.Fill.hub_cut`](Lean/Proofs/OctFillHub.lean#L143) | [Lean](Kernel/lean-types.txt#L2487) · [Kernel](Kernel/statements.txt#L6272) | [Axioms](Kernel/axioms.txt#L542) |
| 543 | [`Oct.Fill.fan`](Lean/Proofs/OctFillHub.lean#L199) | [Lean](Kernel/lean-types.txt#L2492) · [Kernel](Kernel/statements.txt#L6284) | [Axioms](Kernel/axioms.txt#L543) |
| 544 | [`Oct.Fill.peripheral`](Lean/Proofs/OctFillDegree.lean#L27) | [Lean](Kernel/lean-types.txt#L2495) · [Kernel](Kernel/statements.txt#L6291) | [Axioms](Kernel/axioms.txt#L544) |
| 545 | [`Oct.Fill.obstruction_graph`](Lean/Proofs/OctFillDegree.lean#L69) | [Lean](Kernel/lean-types.txt#L2499) · [Kernel](Kernel/statements.txt#L6300) | [Axioms](Kernel/axioms.txt#L545) |
| 546 | [`Oct.Fill.fixed_to_amenable`](Lean/Proofs/OctFillDegree.lean#L99) | [Lean](Kernel/lean-types.txt#L2509) · [Kernel](Kernel/statements.txt#L6330) | [Axioms](Kernel/axioms.txt#L546) |
| 547 | [`Oct.Fill.leaf_crossings`](Lean/Proofs/OctFillLoad.lean#L47) | [Lean](Kernel/lean-types.txt#L2514) · [Kernel](Kernel/statements.txt#L6341) | [Axioms](Kernel/axioms.txt#L547) |
| 548 | [`Oct.Fill.leaf_count`](Lean/Proofs/OctFillLoad.lean#L62) | [Lean](Kernel/lean-types.txt#L2518) · [Kernel](Kernel/statements.txt#L6349) | [Axioms](Kernel/axioms.txt#L548) |
| 549 | [`Oct.Fill.leaf_majority`](Lean/Proofs/OctFillLoad.lean#L82) | [Lean](Kernel/lean-types.txt#L2522) · [Kernel](Kernel/statements.txt#L6358) | [Axioms](Kernel/axioms.txt#L549) |
| 550 | [`Oct.Fill.Motion.simultaneous`](Lean/Proofs/OctFillFlex.lean#L120) | [Lean](Kernel/lean-types.txt#L2526) · [Kernel](Kernel/statements.txt#L6366) | [Axioms](Kernel/axioms.txt#L550) |
| 551 | [`Oct.Fill.Motion.pressure_or_open`](Lean/Proofs/OctFillPressure.lean#L98) | [Lean](Kernel/lean-types.txt#L2531) · [Kernel](Kernel/statements.txt#L6376) | [Axioms](Kernel/axioms.txt#L551) |
| 552 | [`Oct.Fill.Motion.needed_rows`](Lean/Proofs/OctFillSeal.lean#L69) | [Lean](Kernel/lean-types.txt#L2535) · [Kernel](Kernel/statements.txt#L6386) | [Axioms](Kernel/axioms.txt#L552) |
| 553 | [`Oct.Fill.Motion.final_test`](Lean/Proofs/OctFillException.lean#L36) | [Lean](Kernel/lean-types.txt#L2549) · [Kernel](Kernel/statements.txt#L6417) | [Axioms](Kernel/axioms.txt#L553) |
| 554 | [`Oct.Fill.Motion.freeze_gap`](Lean/Proofs/OctFillException.lean#L55) | [Lean](Kernel/lean-types.txt#L2551) · [Kernel](Kernel/statements.txt#L6422) | [Axioms](Kernel/axioms.txt#L554) |
| 555 | [`Oct.One.checked`](Lean/Proofs/OctSoloVerify.lean#L47) | [Lean](Kernel/lean-types.txt#L2556) · [Kernel](Kernel/statements.txt#L6430) | [Axioms](Kernel/axioms.txt#L555) |
| 556 | [`Oct.One.shape_of_rare`](Lean/Proofs/OctSoloRank.lean#L78) | [Lean](Kernel/lean-types.txt#L2558) · [Kernel](Kernel/statements.txt#L6436) | [Axioms](Kernel/axioms.txt#L556) |
| 557 | [`Oct.One.start`](Lean/Proofs/OctSoloVisible.lean#L48) | [Lean](Kernel/lean-types.txt#L2559) · [Kernel](Kernel/statements.txt#L6442) | [Axioms](Kernel/axioms.txt#L557) |
| 558 | [`Oct.One.example_all`](Lean/Proofs/OctSoloValue.lean#L24) | [Lean](Kernel/lean-types.txt#L2561) · [Kernel](Kernel/statements.txt#L6447) | [Axioms](Kernel/axioms.txt#L558) |
| 559 | [`Oct.One.equality_parameters`](Lean/Proofs/OctSoloBound.lean#L41) | [Lean](Kernel/lean-types.txt#L2563) · [Kernel](Kernel/statements.txt#L6453) | [Axioms](Kernel/axioms.txt#L559) |
| 560 | [`Oct.One.finite_bound`](Lean/Proofs/OctSoloBound.lean#L70) | [Lean](Kernel/lean-types.txt#L2565) · [Kernel](Kernel/statements.txt#L6459) | [Axioms](Kernel/axioms.txt#L560) |
| 561 | [`Oct.Fill.Motion.arbitrary_rates`](Lean/Proofs/OctFillJacobian.lean#L24) | [Lean](Kernel/lean-types.txt#L2568) · [Kernel](Kernel/statements.txt#L6468) | [Axioms](Kernel/axioms.txt#L561) |
| 562 | [`Oct.Fill.Motion.expand_delta`](Lean/Proofs/OctFillJacobian.lean#L84) | [Lean](Kernel/lean-types.txt#L2571) · [Kernel](Kernel/statements.txt#L6474) | [Axioms](Kernel/axioms.txt#L562) |
| 563 | [`Oct.Fill.Motion.alternative`](Lean/Proofs/OctFillLoads.lean#L40) | [Lean](Kernel/lean-types.txt#L2580) · [Kernel](Kernel/statements.txt#L6491) | [Axioms](Kernel/axioms.txt#L563) |
| 564 | [`Oct.Fill.Motion.locked_or_open`](Lean/Proofs/OctFillLocked.lean#L32) | [Lean](Kernel/lean-types.txt#L2582) · [Kernel](Kernel/statements.txt#L6501) | [Axioms](Kernel/axioms.txt#L564) |
| 565 | [`Oct.Fill.Motion.separate_tests`](Lean/Proofs/OctFillLocked.lean#L61) | [Lean](Kernel/lean-types.txt#L2587) · [Kernel](Kernel/statements.txt#L6517) | [Axioms](Kernel/axioms.txt#L565) |
| 566 | [`Oct.Fill.Motion.matrix_open`](Lean/Proofs/OctFillMatrix.lean#L86) | [Lean](Kernel/lean-types.txt#L2596) · [Kernel](Kernel/statements.txt#L6534) | [Axioms](Kernel/axioms.txt#L566) |
| 567 | [`Oct.Fill.Motion.pressure_iff`](Lean/Proofs/OctFillMatrix.lean#L70) | [Lean](Kernel/lean-types.txt#L2607) · [Kernel](Kernel/statements.txt#L6559) | [Axioms](Kernel/axioms.txt#L567) |
| 568 | [`Oct.Fill.Motion.row_zero`](Lean/Proofs/OctFillMatrix.lean#L49) | [Lean](Kernel/lean-types.txt#L2611) · [Kernel](Kernel/statements.txt#L6566) | [Axioms](Kernel/axioms.txt#L568) |
| 569 | [`Oct.Fill.Motion.affine_theorem`](Lean/Proofs/OctFillMixed.lean#L38) | [Lean](Kernel/lean-types.txt#L2615) · [Kernel](Kernel/statements.txt#L6579) | [Axioms](Kernel/axioms.txt#L569) |
| 570 | [`Oct.Fill.Motion.on_tile`](Lean/Proofs/OctFillMotion.lean#L115) | [Lean](Kernel/lean-types.txt#L2625) · [Kernel](Kernel/statements.txt#L6600) | [Axioms](Kernel/axioms.txt#L570) |
| 571 | [`Oct.Fill.Motion.staged`](Lean/Proofs/OctFillOrder.lean#L58) | [Lean](Kernel/lean-types.txt#L2627) · [Kernel](Kernel/statements.txt#L6606) | [Axioms](Kernel/axioms.txt#L571) |
| 572 | [`Oct.Fill.Motion.jam_set`](Lean/Proofs/OctFillOrder.lean#L64) | [Lean](Kernel/lean-types.txt#L2632) · [Kernel](Kernel/statements.txt#L6618) | [Axioms](Kernel/axioms.txt#L572) |
| 573 | [`Oct.Fill.Motion.routes_move`](Lean/Proofs/OctFillPrice.lean#L125) | [Lean](Kernel/lean-types.txt#L2642) · [Kernel](Kernel/statements.txt#L6655) | [Axioms](Kernel/axioms.txt#L573) |
| 574 | [`Oct.Fill.Motion.distinct`](Lean/Proofs/OctFillPrice.lean#L177) | [Lean](Kernel/lean-types.txt#L2648) · [Kernel](Kernel/statements.txt#L6666) | [Axioms](Kernel/axioms.txt#L574) |
| 575 | [`Oct.Fill.Motion.charges_exist`](Lean/Proofs/OctFillRecovery.lean#L31) | [Lean](Kernel/lean-types.txt#L2650) · [Kernel](Kernel/statements.txt#L6670) | [Axioms](Kernel/axioms.txt#L575) |
| 576 | [`Oct.Fill.Motion.reduce_budget`](Lean/Proofs/OctFillRecovery.lean#L67) | [Lean](Kernel/lean-types.txt#L2652) · [Kernel](Kernel/statements.txt#L6675) | [Axioms](Kernel/axioms.txt#L576) |
| 577 | [`Oct.Fill.Motion.full_pressure`](Lean/Proofs/OctFillStress.lean#L76) | [Lean](Kernel/lean-types.txt#L2662) · [Kernel](Kernel/statements.txt#L6688) | [Axioms](Kernel/axioms.txt#L577) |
| 578 | [`Oct.Fill.Motion.matrix_reduction`](Lean/Proofs/OctFillTest.lean#L50) | [Lean](Kernel/lean-types.txt#L2668) · [Kernel](Kernel/statements.txt#L6717) | [Axioms](Kernel/axioms.txt#L578) |
| 579 | [`Oct.Fill.Motion.active_trap`](Lean/Proofs/OctFillTest.lean#L32) | [Lean](Kernel/lean-types.txt#L2670) · [Kernel](Kernel/statements.txt#L6722) | [Axioms](Kernel/axioms.txt#L579) |
| 580 | [`Oct.Fill.Motion.axes_exist`](Lean/Proofs/OctFillJacobian.lean#L78) | [Lean](Kernel/lean-types.txt#L2676) · [Kernel](Kernel/statements.txt#L6733) | [Axioms](Kernel/axioms.txt#L580) |
| 581 | [`Oct.Fill.Motion.work_expansion`](Lean/Proofs/OctFillMatrix.lean#L31) | [Lean](Kernel/lean-types.txt#L2682) · [Kernel](Kernel/statements.txt#L6743) | [Axioms](Kernel/axioms.txt#L581) |
| 582 | [`Oct.One.action_complete`](Lean/Proofs/OctSoloOrient.lean#L73) | [Lean](Kernel/lean-types.txt#L2687) · [Kernel](Kernel/statements.txt#L6757) | [Axioms](Kernel/axioms.txt#L582) |
| 583 | [`Oct.One.targets`](Lean/Proofs/OctSoloRods.lean#L76) | [Lean](Kernel/lean-types.txt#L2689) · [Kernel](Kernel/statements.txt#L6765) | [Axioms](Kernel/axioms.txt#L583) |
| 584 | [`Oct.One.place_both`](Lean/Proofs/OctSoloPlace.lean#L72) | [Lean](Kernel/lean-types.txt#L2696) · [Kernel](Kernel/statements.txt#L6781) | [Axioms](Kernel/axioms.txt#L584) |
| 585 | [`Oct.One.at_corners`](Lean/Proofs/OctSoloCorner.lean#L55) | [Lean](Kernel/lean-types.txt#L2698) · [Kernel](Kernel/statements.txt#L6799) | [Axioms](Kernel/axioms.txt#L585) |
| 586 | [`Oct.One.equality_sites`](Lean/Proofs/OctSoloCorner.lean#L65) | [Lean](Kernel/lean-types.txt#L2700) · [Kernel](Kernel/statements.txt#L6807) | [Axioms](Kernel/axioms.txt#L586) |
| 587 | [`Oct.One.corner_haus`](Lean/Proofs/OctSoloGlobal.lean#L20) | [Lean](Kernel/lean-types.txt#L2707) · [Kernel](Kernel/statements.txt#L6828) | [Axioms](Kernel/axioms.txt#L587) |
| 588 | [`Oct.One.single_bound`](Lean/Proofs/OctSoloGlobal.lean#L49) | [Lean](Kernel/lean-types.txt#L2709) · [Kernel](Kernel/statements.txt#L6834) | [Axioms](Kernel/axioms.txt#L588) |
| 589 | [`Oct.One.valid_one`](Lean/Proofs/OctSoloGlobal.lean#L63) | [Lean](Kernel/lean-types.txt#L2711) · [Kernel](Kernel/statements.txt#L6839) | [Axioms](Kernel/axioms.txt#L589) |
| 590 | [`Oct.One.model_eq`](Lean/Proofs/OctSoloExample.lean#L49) | [Lean](Kernel/lean-types.txt#L2712) · [Kernel](Kernel/statements.txt#L6841) | [Axioms](Kernel/axioms.txt#L590) |
| 591 | [`Oct.One.interior`](Lean/Proofs/OctSoloExample.lean#L56) | [Lean](Kernel/lean-types.txt#L2714) · [Kernel](Kernel/statements.txt#L6846) | [Axioms](Kernel/axioms.txt#L591) |
| 592 | [`Oct.One.reach`](Lean/Proofs/OctSoloMatch.lean#L77) | [Lean](Kernel/lean-types.txt#L2717) · [Kernel](Kernel/statements.txt#L6852) | [Axioms](Kernel/axioms.txt#L592) |
| 593 | [`Oct.One.no_cheaper`](Lean/Proofs/OctSoloOptimal.lean#L16) | [Lean](Kernel/lean-types.txt#L2719) · [Kernel](Kernel/statements.txt#L6859) | [Axioms](Kernel/axioms.txt#L593) |
| 594 | [`Oct.One.attained`](Lean/Proofs/OctSoloOptimal.lean#L38) | [Lean](Kernel/lean-types.txt#L2721) · [Kernel](Kernel/statements.txt#L6865) | [Axioms](Kernel/axioms.txt#L594) |
| 595 | [`Oct.One.exact_one`](Lean/Proofs/OctSoloOptimal.lean#L48) | [Lean](Kernel/lean-types.txt#L2724) · [Kernel](Kernel/statements.txt#L6871) | [Axioms](Kernel/axioms.txt#L595) |
| 596 | [`Oct.One.forced`](Lean/Proofs/OctSoloRigid.lean#L70) | [Lean](Kernel/lean-types.txt#L2725) · [Kernel](Kernel/statements.txt#L6876) | [Axioms](Kernel/axioms.txt#L596) |
| 597 | [`Oct.One.near_model`](Lean/Proofs/OctSoloSimilar.lean#L84) | [Lean](Kernel/lean-types.txt#L2730) · [Kernel](Kernel/statements.txt#L6885) | [Axioms](Kernel/axioms.txt#L597) |
| 598 | [`Oct.One.realized`](Lean/Proofs/OctSoloFinal.lean#L49) | [Lean](Kernel/lean-types.txt#L2733) · [Kernel](Kernel/statements.txt#L6894) | [Axioms](Kernel/axioms.txt#L598) |
| 599 | [`Oct.One.equivalent`](Lean/Proofs/OctSoloFinal.lean#L63) | [Lean](Kernel/lean-types.txt#L2735) · [Kernel](Kernel/statements.txt#L6902) | [Axioms](Kernel/axioms.txt#L599) |
| 600 | [`Oct.One.equivalent_corners`](Lean/Proofs/OctSoloFinal.lean#L74) | [Lean](Kernel/lean-types.txt#L2738) · [Kernel](Kernel/statements.txt#L6910) | [Axioms](Kernel/axioms.txt#L600) |

### Targets 601 to 627

| No. | Lean source | Type displays | Lean dependencies |
| ---: | --- | --- | --- |
| 601 | [`Oct.Fill.Bend.acute_padding`](Lean/Proofs/OctFillAcuteChain.lean#L44) | [Lean](Kernel/lean-types.txt#L2741) · [Kernel](Kernel/statements.txt#L6920) | [Axioms](Kernel/axioms.txt#L601) |
| 602 | [`Oct.Fill.Bend.joint_height`](Lean/Proofs/OctFillJointHeight.lean#L83) | [Lean](Kernel/lean-types.txt#L2747) · [Kernel](Kernel/statements.txt#L6941) | [Axioms](Kernel/axioms.txt#L602) |
| 603 | [`Oct.One.Darts.row_sound`](Lean/Proofs/OctDartsForms.lean#L100) | [Lean](Kernel/lean-types.txt#L2752) · [Kernel](Kernel/statements.txt#L6952) | [Axioms](Kernel/axioms.txt#L603) |
| 604 | [`Oct.One.Darts.detected`](Lean/Proofs/OctDartsRank.lean#L63) | [Lean](Kernel/lean-types.txt#L2755) · [Kernel](Kernel/statements.txt#L6959) | [Axioms](Kernel/axioms.txt#L604) |
| 605 | [`Oct.One.Darts.checked`](Lean/Proofs/OctDartsVerify.lean#L77) | [Lean](Kernel/lean-types.txt#L2757) · [Kernel](Kernel/statements.txt#L6966) | [Axioms](Kernel/axioms.txt#L605) |
| 606 | [`Oct.One.Darts.prepare`](Lean/Proofs/OctDartsStart.lean#L22) | [Lean](Kernel/lean-types.txt#L2759) · [Kernel](Kernel/statements.txt#L6972) | [Axioms](Kernel/axioms.txt#L606) |
| 607 | [`Oct.One.Darts.finite_table`](Lean/Proofs/OctDartsTable.lean#L74) | [Lean](Kernel/lean-types.txt#L2761) · [Kernel](Kernel/statements.txt#L6977) | [Axioms](Kernel/axioms.txt#L607) |
| 608 | [`Oct.One.Darts.realizes`](Lean/Proofs/OctDartsDrawing.lean#L70) | [Lean](Kernel/lean-types.txt#L2765) · [Kernel](Kernel/statements.txt#L6989) | [Axioms](Kernel/axioms.txt#L608) |
| 609 | [`Oct.One.Darts.includes`](Lean/Proofs/OctDartsExtra.lean#L37) | [Lean](Kernel/lean-types.txt#L2767) · [Kernel](Kernel/statements.txt#L6994) | [Axioms](Kernel/axioms.txt#L609) |
| 610 | [`Oct.One.Darts.has_extra`](Lean/Proofs/OctDartsExtra.lean#L59) | [Lean](Kernel/lean-types.txt#L2769) · [Kernel](Kernel/statements.txt#L7000) | [Axioms](Kernel/axioms.txt#L610) |
| 611 | [`Oct.One.Darts.reach`](Lean/Proofs/OctDartsHalves.lean#L96) | [Lean](Kernel/lean-types.txt#L2771) · [Kernel](Kernel/statements.txt#L7007) | [Axioms](Kernel/axioms.txt#L611) |
| 612 | [`Oct.One.Darts.full_tests`](Lean/Proofs/OctDartsPose.lean#L89) | [Lean](Kernel/lean-types.txt#L2774) · [Kernel](Kernel/statements.txt#L7016) | [Axioms](Kernel/axioms.txt#L612) |
| 613 | [`Oct.One.Darts.into_tests`](Lean/Proofs/OctDartsPose.lean#L67) | [Lean](Kernel/lean-types.txt#L2775) · [Kernel](Kernel/statements.txt#L7020) | [Axioms](Kernel/axioms.txt#L613) |
| 614 | [`Oct.One.Darts.test_bound`](Lean/Proofs/OctDartsPrice.lean#L18) | [Lean](Kernel/lean-types.txt#L2777) · [Kernel](Kernel/statements.txt#L7025) | [Axioms](Kernel/axioms.txt#L614) |
| 615 | [`Oct.One.Darts.global_bound`](Lean/Proofs/OctDartsPrice.lean#L39) | [Lean](Kernel/lean-types.txt#L2782) · [Kernel](Kernel/statements.txt#L7038) | [Axioms](Kernel/axioms.txt#L615) |
| 616 | [`Oct.One.Darts.prices`](Lean/Proofs/OctDartsPrice.lean#L46) | [Lean](Kernel/lean-types.txt#L2789) · [Kernel](Kernel/statements.txt#L7053) | [Axioms](Kernel/axioms.txt#L616) |
| 617 | [`Oct.One.Darts.shift_cost`](Lean/Proofs/OctDartsFar.lean#L62) | [Lean](Kernel/lean-types.txt#L2792) · [Kernel](Kernel/statements.txt#L7060) | [Axioms](Kernel/axioms.txt#L617) |
| 618 | [`Oct.One.Darts.match_eleven`](Lean/Proofs/OctDartsOmitted.lean#L26) | [Lean](Kernel/lean-types.txt#L2795) · [Kernel](Kernel/statements.txt#L7069) | [Axioms](Kernel/axioms.txt#L618) |
| 619 | [`Oct.One.Darts.corners_omitted`](Lean/Proofs/OctDartsOmitted.lean#L46) | [Lean](Kernel/lean-types.txt#L2798) · [Kernel](Kernel/statements.txt#L7078) | [Axioms](Kernel/axioms.txt#L619) |
| 620 | [`Oct.One.Darts.beyond_omitted`](Lean/Proofs/OctDartsOmitted.lean#L50) | [Lean](Kernel/lean-types.txt#L2799) · [Kernel](Kernel/statements.txt#L7082) | [Axioms](Kernel/axioms.txt#L620) |
| 621 | [`Oct.One.Darts.missing`](Lean/Proofs/OctDartsOmitted.lean#L57) | [Lean](Kernel/lean-types.txt#L2801) · [Kernel](Kernel/statements.txt#L7086) | [Axioms](Kernel/axioms.txt#L621) |
| 622 | [`Oct.One.Darts.model_extent`](Lean/Proofs/OctDartsSharp.lean#L43) | [Lean](Kernel/lean-types.txt#L2804) · [Kernel](Kernel/statements.txt#L7094) | [Axioms](Kernel/axioms.txt#L622) |
| 623 | [`Oct.One.Darts.sharp_rates`](Lean/Proofs/OctDartsSharp.lean#L57) | [Lean](Kernel/lean-types.txt#L2806) · [Kernel](Kernel/statements.txt#L7101) | [Axioms](Kernel/axioms.txt#L623) |
| 624 | [`Oct.One.Darts.attained`](Lean/Proofs/OctDartsSharp.lean#L78) | [Lean](Kernel/lean-types.txt#L2809) · [Kernel](Kernel/statements.txt#L7108) | [Axioms](Kernel/axioms.txt#L624) |
| 625 | [`Oct.One.Darts.sharp_probes`](Lean/Proofs/OctDartsFinal.lean#L16) | [Lean](Kernel/lean-types.txt#L2815) · [Kernel](Kernel/statements.txt#L7124) | [Axioms](Kernel/axioms.txt#L625) |
| 626 | [`Oct.One.Darts.probe_attained`](Lean/Proofs/OctDartsFinal.lean#L42) | [Lean](Kernel/lean-types.txt#L2817) · [Kernel](Kernel/statements.txt#L7130) | [Axioms](Kernel/axioms.txt#L626) |
| 627 | [`Oct.One.Darts.unique_at`](Lean/Proofs/OctDartsFinal.lean#L55) | [Lean](Kernel/lean-types.txt#L2824) · [Kernel](Kernel/statements.txt#L7148) | [Axioms](Kernel/axioms.txt#L627) |
