import OctSmoothing

/-! The exact schedule j^(-1/2) with j=n+1. Bernoulli's inequality
gives a quadratic error bound with constant 1 at every n, including n=0. -/

set_option autoImplicit false
noncomputable section
open Oct.Smooth Filter
open scoped Topology
namespace Oct.Motion.Tilt

def eps (n : ℕ) : ℝ := Real.sqrt (1 / ((n : ℝ) + 1))

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_zero : Tendsto eps atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  unfold eps
  simpa [one_div] using h.inv_tendsto_atTop.sqrt

theorem comparison_error (n : ℕ) : kappa n ≤ 1 + eps n ^ 2 := by
  have r : 0 < (n : ℝ) + 1 := by positivity
  have bound : 2 ≤ (1 + eps n ^ 2) ^ (n+1) := by
    refine le_trans ?_ (one_add_mul_le_pow (by nlinarith [sq_nonneg (eps n)]) (n+1))
    rw [Nat.cast_add,Nat.cast_one,eps,Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  apply (pow_le_pow_iff_left₀ (kappa_pos n).le (by positivity) (p_ne n)).mp
  rw [kappa_pow,p,Nat.mul_comm,pow_mul]
  nlinarith

theorem reward_lower {a a' d d' : ℝ} {n : ℕ}
    (budget : a ≤ 1) (estimate : a' ≤ kappa n * a)
    (best : 1 + eps n * d ≤ a' + eps n * d') : d - eps n ≤ d' := by
  have upper := estimate.trans ((mul_le_of_le_one_right (kappa_pos n).le budget).trans
    (comparison_error n))
  apply le_of_mul_le_mul_left _ (eps_pos n)
  linarith only [upper,best]

end Oct.Motion.Tilt
