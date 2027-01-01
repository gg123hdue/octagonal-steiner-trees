import BridgeAccess
/-! Regularity of the weak optimizing limit, before or after unit normalization. No topology of the contracted classes is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open Oct.Extremal (dev cost plain)
open scoped Classical
open Filter _root_.Topology
open Oct.Motion (Mesh)


variable {M J W : Type} [DecidableEq W] {T : Topology M J}
variable {A : Motion.Mesh W} {p : W → Site} {home : Option M ↪ Label A.faces}
variable {lift : Node M J → A.Pt} {O : Site} {t : ℝ} {len : M ⊕ J → ℝ}
variable {x y z : A.Pt} {u : ℝ → A.Pt} {a b : ℝ} {e f : M ⊕ J}

namespace Limit
open Collapse

variable [Fintype M] [Fintype J] [Finite W]
  (h : Limit T A p home lift O t len)
include h


theorem positive_or_cross :
    (Function.Injective h.fibres.free ∧ ∀ e, 0 < len e) ∨
    (Fintype.card (Option M)=4 ∧ Fintype.card J=2 ∧
      Nonempty (Cross t h.drawing.tip h.drawing.radius) ∧
      (4-r)*plain A.faces (Finset.univ.image home) p ≤ 3*∑ e, len e ∧
      alpha*plain A.faces (Finset.univ.image home) p < ∑ e, len e) :=
  h.drawing.dichotomy_cost h.minimality h.access

theorem uncollapsed (budget : (∑ e, len e) ≤ alpha * plain A.faces (Finset.univ.image home) p) :
    Function.Injective h.fibres.free ∧ ∀ e, 0 < len e :=
  h.drawing.all_positive h.minimality h.access budget

theorem regular (many : 2 ≤ Fintype.card M)
    (budget : (∑ e, len e) ≤ alpha * plain A.faces (Finset.univ.image home) p) :
    (∀ e, 0 < len e) ∧ (∀ j, A.Interior (lift (joint j))) ∧
    (∀ e, ∃ u, A.StraightEdge p (lift (T.parent e)) (lift (some e)) u) :=
  ⟨(h.uncollapsed budget).2,h.junction,h.wires many⟩

/-- Strictly below the sharp cross ratio, no positive arm can be lost.
The numerical constant need not coincide with the six-terminal ratio. -/
theorem uncollapsed_below {b : ℝ} (pos : 0 < b) (hi : 3*b < 4-r)
    (budget : (∑ e, len e) ≤ b * plain A.faces (Finset.univ.image home) p) :
    Function.Injective h.fibres.free ∧ ∀ e, 0 < len e := by
  rcases h.positive_or_cross with yes | ⟨_,_,_,price,strict⟩
  · exact yes
  have nonneg := Finset.sum_nonneg (s := Finset.univ) (fun e _ => h.nonneg e)
  have m := nonneg_of_mul_nonneg_right (nonneg.trans budget) pos
  rcases m.eq_or_lt with eq | more
  · rw [← eq, mul_zero] at budget strict
    exact False.elim (not_le.mpr strict budget)
  · exact False.elim (by linarith [mul_lt_mul_of_pos_right hi more])

theorem regular_wide (many : 2 ≤ Fintype.card M)
    (budget : (∑ e, len e) ≤ (17/20 : ℝ) * plain A.faces (Finset.univ.image home) p) :
    (∀ e, 0 < len e) ∧ (∀ j, A.Interior (lift (joint j))) ∧
    (∀ e, ∃ u, A.StraightEdge p (lift (T.parent e)) (lift (some e)) u) :=
  ⟨(h.uncollapsed_below (b := 17/20) (by norm_num) (by linarith [r_hi]) budget).2,
   h.junction,h.wires many⟩

theorem optimum : cost A.faces (Finset.univ.image home) p = ∑ e, len e := by
  refine le_antisymm ?_ h.minimal
  rw [← h.bill]
  exact steiner_le h.least.travel h.least.covers

end Limit

end Oct.Bridge.Rooted
