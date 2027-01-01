import MarkedGauge
import MarkedSide

/-! Retain exactly one side of a seam while preserving the full signed
tree, with no assumption on junction coincidences or zero lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Smooth
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {A : Tree M J} {L R : Complex V} {p : V → XY} {z : V} {t : ℝ} {l : M ⊕ J → ℝ}
  {a : Option M → Label (L ∪ R)}

theorem Seam.divide (h : Seam L R (dev p) z) (many : 2 ≤ Fintype.card M)
    (g : Reserve L p (Fintype.card (Option M))) (k : Reserve R p (Fintype.card (Option M)))
    (d : Earned A (L ∪ R) a p t l) :
    (Earned A L (h.leftLabel ∘ a) p t l ∧ Tracks (L ∪ R) L p a (h.leftLabel ∘ a)) ∨
    (Earned A R (h.rightLabel ∘ a) p t l ∧ Tracks (L ∪ R) R p a (h.rightLabel ∘ a)) := by
  obtain ⟨f,u⟩ := d.witness
  let b := h.leftLabel ∘ a
  let c := h.rightLabel ∘ a
  let F := h.leftPoint ∘ f
  let H := h.rightPoint ∘ f
  have left (i) : F (leaf i) = asPoint _ (b i) := by
    rw [show F (leaf i) = h.leftPoint (f (leaf i)) from rfl,u.mark];exact (h.fixes _).1
  have right (i) : H (leaf i) = asPoint _ (c i) := by
    rw [show H (leaf i) = h.rightPoint (f (leaf i)) from rfl,u.mark];exact (h.fixes _).2
  have joint (i) : b i = h.lz ∨ c i = h.rz := by
    by_cases hi : (a i).val ∈ vertices L
    · right; simp only [c,Function.comp_apply,rightLabel,dite_eq_left hi]
    · left; simp only [b,Function.comp_apply,leftLabel,dite_eq_right hi]
  have low : 1 ≤ alpha * plain L (stamp b) p + alpha * plain R (stamp c) p := by
    rw [←mul_add]
    have sum := h.price g.solid k.solid id (stamp a)
    rw [stamp,image_image,image_image] at sum
    exact d.value.trans (mul_le_mul_of_nonneg_left sum alpha_pos.le)
  have gk := h.solid g.solid k.solid
  have high : (∑ e, pathDist L (dev p) (F (A.parent e)) (F (some e))) +
      (∑ e, pathDist R (dev p) (H (A.parent e)) (H (some e))) ≤ 1 := by
    rw [←sum_add_distrib,←d.one]
    exact sum_le_sum fun e _ => (h.oct_split g.solid k.solid _ _).trans_eq
      (u.distance gk d.lo d.hi d.nonneg e)
  have select := single_side many g k h.lz h.rz joint _ _
    (charge g.solid A left) (charge k.solid A right) low high
  rcases select with ⟨price,flat,i,hi⟩ | ⟨price,flat,i,hi⟩
  · refine Or.inl (d.project gk g.solid u subset_union_left h.leftPoint
      (fun j => (h.fixes _).1) ?_ ?_ price)
    · intro x y
      exact (le_add_of_nonneg_right (k.solid.test.nn _ _)).trans
        (h.gauge_split g.solid k.solid x y)
    · intro j
      have w := charge_zero (f:=H) k.solid A flat j (leaf i)
      rw [right,hi] at w
      exact (h.residual g.solid k.solid _).1.trans w
  · refine Or.inr (d.project gk k.solid u subset_union_right h.rightPoint
      (fun j => (h.fixes _).2) ?_ ?_ price)
    · intro x y
      exact (le_add_of_nonneg_left (g.solid.test.nn _ _)).trans
        (h.gauge_split g.solid k.solid x y)
    · intro j
      have w := charge_zero (f:=F) g.solid A flat j (leaf i)
      rw [left,hi] at w
      exact (h.residual g.solid k.solid _).2.trans w

end Oct.Marked
