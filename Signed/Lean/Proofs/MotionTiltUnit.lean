import MotionTiltRank
import MotionTiltRetile
import MotionNormalize

/-! Fixed-type unit reduction. The maximizing diagram and the unit
mesh have identical intrinsic arrays before the last homothety. No
convexity of the development or uniqueness of an optimizing sequence
is assumed. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Lattice Oct.Bridge.Rooted Oct.Arbor Filter
open Oct.Extremal (dev Clear)
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J K : Type} [DecidableEq M] [DecidableEq K]
    [Fintype M] [Fintype J] [Fintype K]
    {T : Mesh (Labels M K)} {A : Tree M J} {D : Reward T} {d : ℝ}
    (g : Selected A (chosen M K) T D d)

theorem Selected.level_limit :
    Tendsto (fun n => level T n (g.path n).1) commonLimit
      (𝓝 ((Oct.alpha * (Fintype.card M : ℝ))⁻¹)) := by
  have eq : price (base T g.limit.1) (marked M K) = Oct.alpha⁻¹ := by
    apply mul_left_cancel₀ alpha_pos.ne'
    rw [mul_inv_cancel₀ alpha_pos.ne']
    exact g.exact_price.2
  have lim := (price_joint T (marked M K) along_id g.tends.fst_nhds).div_const
    (Fintype.card M : ℝ)
  rw [eq,div_eq_mul_inv,← mul_inv] at lim
  exact lim

/-- A regular extremal limit yields an actual frozen state on a
positive equilateral octagonal disk. The marked topology A survives
unchanged, including all signs and colours. -/
theorem unit_maximum (A : Tree M J) {S : Set (Mesh (Labels M K))}
    (D : ∀ T : Mesh (Labels M K), Reward T) (d : ℝ)
    (many : 2 ≤ Fintype.card M)
    (ref : ∃ T ∈ S, ∃ p ∈ equal A T (chosen M K) (marked M K) Oct.alpha, (D T).goal p = d)
    (upper : ∀ T ∈ S, ∀ p ∈ equal A T (chosen M K) (marked M K) Oct.alpha, (D T).goal p ≤ d)
    (good : ∀ T ∈ S, ∀ p ∈ equal A T (chosen M K) (marked M K) Oct.alpha,
      (D T).goal p = d → Positive T.faces (dev p) ∧
        Clear T.faces (anchors T (chosen M K)) p ∧ (∀ i, sqLen (p i) < 4))
    (support : ∀ T ∈ S, ∀ n (z : Layout M J K), z.T = A →
      Positive T.faces (dev z.p) → z.FixedBonus T n ((D T).smooth n)) :
    ∃ T ∈ S, ∃ p ∈ equal A T (chosen M K) (marked M K) Oct.alpha,
      (D T).goal p = d ∧ IsEmpty K ∧
      ∃ (U : Mesh (Labels M K)) (t : ℝ) (l : M ⊕ J → ℝ) (Y : Tree.Node M J → U.Pt),
        (t = 0 ∨ t = 1) ∧ Frozen A U (chosen M K) p t l Y ∧
        Positive U.faces (dev p) ∧ base U p = base T p ∧
        UnitMesh U.faces (dev ((Oct.alpha * (Fintype.card M : ℝ)) • p)) ∧
        Positive U.faces (dev ((Oct.alpha * (Fintype.card M : ℝ)) • p)) := by
  obtain ⟨T,hT,⟨g⟩⟩ := compact_select A (chosen M K) D d ref upper
  obtain ⟨pos,clear,slack⟩ := good T hT _ g.exact_price g.attained
  obtain ⟨empty,pure,U,rank⟩ := g.ranked many pos clear slack (support T hT)
  have positive := rank.mono fun _ h => h.positive
  have tiles := rank.mono fun _ h => h.retiled
  have factor : 0 < (Oct.alpha * (Fintype.card M : ℝ))⁻¹ :=
    inv_pos.mpr (mul_pos alpha_pos (by exact_mod_cast (by omega : 0 < Fintype.card M)))
  obtain ⟨hp,unit,scaled⟩ := U.unit_limit along_id g.tends.fst_nhds g.level_limit factor
    (rank.mono fun _ h => h.cells) positive
  rw [inv_inv] at unit scaled
  obtain ⟨Y,frozen⟩ := transport_limit g.tends (g.eventually_best.mono fun _ h => h.1) tiles positive
  exact ⟨T,hT,g.limit.1,g.exact_price,g.attained,empty,U,_,_,Y,pure,frozen,hp,
    same_base_limit g.tends.fst_nhds tiles,unit,scaled⟩

end Oct.Motion.Tilt
