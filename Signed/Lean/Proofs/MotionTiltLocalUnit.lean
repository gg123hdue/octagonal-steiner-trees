import MotionTiltLocal
import MotionTiltRetile
import MotionNormalize

/-! Limit of locally optimized fixed-topology states. The same
direction parameter and every length are kept after retiling. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Lattice Oct.Bridge.Rooted Oct.Arbor Filter
open Oct.Extremal (dev)
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J K : Type} [DecidableEq M] [DecidableEq K]
    [Fintype M] [Fintype J] [Fintype K]
    {T U : Mesh (Labels M K)} {A : Tree M J} {D : Reward T} {d : ℝ}
    {X : Set (FixedState M J T)}
    (g : SelectedIn A (chosen M K) T D d X)

theorem SelectedIn.level_limit :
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

theorem SelectedIn.normalize
    (many : 2 ≤ Fintype.card M) (sub : X ⊆ states A T (chosen M K))
    (rank : ∀ᶠ n in commonLimit, Ranked T U n (g.path n).1) :
    ∃ Y, Frozen A U (chosen M K) g.limit.1 g.limit.2.1.2 g.limit.2.1.1 Y ∧
      Positive U.faces (dev g.limit.1) ∧ base U g.limit.1 = base T g.limit.1 ∧
      UnitMesh U.faces (dev ((Oct.alpha * (Fintype.card M : ℝ)) • g.limit.1)) ∧
      Positive U.faces (dev ((Oct.alpha * (Fintype.card M : ℝ)) • g.limit.1)) := by
  have positive := rank.mono fun _ h => h.positive
  have tiles := rank.mono fun _ h => h.retiled
  have factor : 0 < (Oct.alpha * (Fintype.card M : ℝ))⁻¹ :=
    inv_pos.mpr (mul_pos alpha_pos (by exact_mod_cast (by omega : 0 < Fintype.card M)))
  obtain ⟨hp,unit,scaled⟩ := U.unit_limit along_id g.tends.fst_nhds g.level_limit factor
    (rank.mono fun _ h => h.cells) positive
  rw [inv_inv] at unit scaled
  obtain ⟨Y,frozen⟩ := transport_limit g.tends (g.eventually_best.mono fun _ h => sub h.1) tiles positive
  exact ⟨Y,frozen,hp,same_base_limit g.tends.fst_nhds tiles,unit,scaled⟩

end Oct.Motion.Tilt
