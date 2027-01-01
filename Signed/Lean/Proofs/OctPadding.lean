import OctFill
import OctPricePadding

/-! The infimum at fixed cardinality: arbitrarily many extra
terminals on the same minimizer, with no change of Steiner cost. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Oct.Density
open Marked MST Oct.Lattice Motion.PlaneLift Finset MeasureTheory
open scoped Classical ENNReal

variable {s t : Finset Plane} {C : Set Plane} {x y : Plane} {δ : ℝ}

theorem ratio_pad (two : 2 ≤ s.card) (m : IsConnected C) (sub : ↑s ⊆ C)
    (opt : μH[1] C = ENNReal.ofReal (steiner dist s))
    (i : x ∈ s) {q r : ℝ} (target : steiner dist s / terminalPrice s < q)
    (radius : 0 < r) {n : ℕ} (big : s.card ≤ n) :
    ∃ t : Finset Plane, t.card = n ∧ s ⊆ t ∧ ↑t ⊆ C ∧
      (∀ z ∈ t, z ∉ s → dist x z < r) ∧
      steiner dist t = steiner dist s ∧ steiner dist t / terminalPrice t < q := by
  have p := (terminal_positive _).mpr two
  have pos := lt_of_le_of_lt (div_nonneg (steiner_nn s) p.le) target
  have gap := (div_lt_iff₀ p).mp target
  let d := (q*terminalPrice s - steiner dist s) / (q * ((n:ℝ) + 1))
  have hd : 0 < d := div_pos (sub_pos.mpr gap) (by positivity)
  obtain ⟨t,a,b,c,e⟩ := fill m sub two i (lt_min radius hd) n big
  have small (z : Plane) (j : z ∈ t) (g : z ∉ s) : dist x z < d :=
    (lt_min_iff.mp (e z j g)).2
  have lower := close b i hd small
  rw [a] at lower
  have equal := same b c m opt
  refine ⟨t,a,b,c,fun z j g => (lt_min_iff.mp (e z j g)).1,equal,?_⟩
  rw [equal,div_lt_iff₀ ((terminal_positive t).mpr (by omega))]
  have k : q * ((n:ℝ)+1) * d = q*terminalPrice s - steiner dist s := by
    exact mul_div_cancel₀ _ (by positivity)
  have l := mul_le_mul_of_nonneg_left lower pos.le
  nlinarith only [k,l,mul_pos pos hd]

end Oct.Density
