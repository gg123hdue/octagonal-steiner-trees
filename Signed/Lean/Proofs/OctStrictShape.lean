import OctStrictUniform

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Arbor.Skeleton
open Oct.Lattice Oct.Direct Oct.Select Oct.Motion Oct.Marked Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
variable {M J : Type} (t : Skeleton M J) [Fintype M] [Fintype J] [Nonempty J]
variable {H : V → ℝ}
theorem strict_orient (cost : StrictCost H) {z : M ⊕ J → V}
    (positive : ∀ i, 0 < N (z i))
    (minim : ∀ m, mass z ≤ mass (z + t.motions m))
    (secondary : t.Secondary H z) :
    ∃ (R : Tree M J) (F : V → V) (s : ℝ), R.outgoing=t.out ∧ Move F ∧
      0 ≤ s ∧ s ≤ 1 ∧ ∀ e, F (z e) = R.diff s (N ∘ z) e := by
  let D i := (N (z i))⁻¹ • z i
  have unit (i) : N (D i) = 1 := by
    simp only [D,N_smul,abs_of_pos (inv_pos.mpr (positive i))]
    exact inv_mul_cancel₀ (positive i).ne'
  have dir (i) : z i = N (z i) • D i := (smul_inv_smul₀ (positive i).ne' _).symm
  obtain ⟨j,hj⟩ := t.junction
  obtain ⟨frame,c,hc,col⟩ := t.strict_uniform cost hj minim secondary dir positive unit
  obtain ⟨F,s,σ,hF,h0,h1,hσ,hd⟩ := expose_frame frame
  refine ⟨decorate hc hσ,F,s,rfl,hF,h0,h1,?_⟩
  intro e
  have hm := congrArg F (dir e)
  rw [hF.scalar,col,signed_move hF,hd,←mul_smul,mul_comm] at hm
  exact hm

/-- The directions give a single motion-tree formula for *all* vertices. -/
theorem strict_shape (cost : StrictCost H) {p : Tree.Node M J → V}
    (positive : ∀ i, 0 < N (t.vec p i))
    (minim : ∀ m, mass (t.vec p) ≤ mass (t.vec p + t.motions m))
    (secondary : t.Secondary H (t.vec p)) :
    ∃ (R : Tree M J) (F : V → V) (s : ℝ), R.outgoing=t.out ∧ Move F ∧
      0 ≤ s ∧ s ≤ 1 ∧ ∀ i, F (p i - p none) = R.nodePoint s (N ∘ t.vec p) i := by
  obtain ⟨R,F,s,r,h,a,b,eq⟩ := t.strict_orient cost positive minim secondary
  refine ⟨R,F,s,r,h,a,b,?_⟩
  refine integrate (q:=fun i => F (p i - p none)) r (by rw [h.sub,sub_self]) ?_
  intro e
  change F (p (some e) - p none) - F (p (t.parent e) - p none) = _
  rw [← h.sub,sub_sub_sub_cancel_right]
  exact eq e

/-- The direct secondary selection criterion on the trivalent stratum. -/
theorem strict_formula (cost : StrictCost H) {p : Tree.Node M J → V}
    (positive : ∀ e, p (some e) ≠ p (t.parent e))
    (shortest : mass (t.vec p) = steiner dist (siteSet p))
    (tie : t.LocalTie H (t.vec p)) :
    ∃ (R : Tree M J) (F : V → V) (s : ℝ), R.outgoing=t.out ∧ Move F ∧
      0 ≤ s ∧ s ≤ 1 ∧ ∀ i, F (p i - p none) = R.nodePoint s (N ∘ t.vec p) i := by
  have opt := t.primary shortest
  exact t.strict_shape cost (fun i => (N_pos_iff _).mpr (sub_ne_zero.mpr (positive i)))
    opt (t.extend_tie cost opt tie)

end Oct.Arbor.Skeleton

#print axioms Oct.Arbor.Skeleton.strict_formula
