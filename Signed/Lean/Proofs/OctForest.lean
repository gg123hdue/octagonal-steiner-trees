import OctPressure
import OctShapes
/-! Directed incidence mixtures and the induced forest inequality. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Pressure
open Finset Oct.MST

variable {I J X : Type*} [DecidableEq I] [Fintype J]

def rate (T : J → Finset (I × I)) (w : J → ℝ) (b : ℝ) (e : I × I) : ℝ :=
  ∑ j, if e ∈ T j then w j * b else 0

variable {T : J → Finset (I × I)} {w : J → ℝ} {b : ℝ}

theorem rate_nn (T : J → Finset (I × I)) (hw : Mixture w) (hb : 0 ≤ b)
    (e : I × I) : 0 ≤ rate T w b e := by
  apply sum_nonneg
  intro j _
  split
  · exact mul_nonneg (hw.nonneg _) hb
  · exact le_rfl

theorem rate_zero (w : J → ℝ) (b : ℝ) {e : I × I}
    (h : ∀ j, e ∉ T j) : rate T w b e = 0 := by simp [rate,h]

theorem rate_sum (s : Finset (I × I)) :
    ∑ e ∈ s, rate T w b e = ∑ j, (w j * b) * ((s ∩ T j).card : ℝ) := by
  unfold rate
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_ite_mem, sum_const,nsmul_eq_mul,mul_comm]

variable [Fintype I]

theorem rate_cap (h : ∀ j, Shape univ (T j)) (hw : Mixture w) (hb : 0 ≤ b)
    (U : Finset I) :
    ∑ e ∈ U ×ˢ U, rate T w b e ≤ b * ((U.card - 1 : ℕ) : ℝ) := by
  rw [rate_sum]
  calc
    _ ≤ ∑ j, (w j * b) * ((U.card - 1 : ℕ) : ℝ) := by
      refine sum_le_sum ?_
      intro j _
      have e : U ×ˢ U ∩ T j = (T j).filter (within U) := by
        ext a
        simp [within,and_comm,and_assoc]
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw.nonneg j) hb)
      exact Nat.cast_le.mpr (by simpa using (h j).subcount U)
    _ = _ := by rw [← sum_mul, ←sum_mul, hw.total, one_mul]

theorem rate_load (T : J → Finset (I × I)) (w : J → ℝ) (b : ℝ)
    (g : I × I → X → Vec) :
    ∑ e, rate T w b e • g e = ∑ j, w j • b • ∑ e ∈ T j, g e := by
  simp only [rate,Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [ite_smul,zero_smul,sum_ite_mem,univ_inter]
  simp [mul_smul,Finset.smul_sum]

end Oct.Pressure
