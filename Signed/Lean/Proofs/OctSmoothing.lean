import Mathlib.Data.Fin.VecNotation
import OctLatticeNorm
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Real analytic smoothing of the regular octagonal norm.
Index n stands for j=n+1 in the paper, so all exponents are positive. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Smooth
open Oct.Lattice Filter Topology

abbrev V := ℝ × ℝ
def E (i : Fin 4) (v : V) : ℝ := ![v.1 + q*v.2,v.1 - q*v.2,v.2 + q*v.1,v.2 - q*v.1] i

theorem E_add (i : Fin 4) (x y : V) : E i (x+y) = E i x + E i y := by
  fin_cases i <;> simp [E] <;> ring
theorem E_sub (i : Fin 4) (x y : V) : E i (x-y) = E i x - E i y := by
  fin_cases i <;> simp [E] <;> ring
theorem E_smul (i : Fin 4) (a : ℝ) (x : V) : E i (a • x) = a * E i x := by
  fin_cases i <;> simp [E] <;> ring

private theorem two_abs (x y : ℝ) :
    max |x+y| |x-y| = |x| + |y| := by
  refine le_antisymm (max_le (abs_add_le _ _) (abs_sub _ _)) ?_
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy]
    exact le_max_of_le_left (le_abs_self _)
  · rw [abs_of_nonneg hx,abs_of_nonpos hy,←sub_eq_add_neg]
    exact le_max_of_le_right (le_abs_self _)
  · rw [abs_of_nonpos hx,abs_of_nonneg hy,show -x+y = -(x-y) by ring]
    exact le_max_of_le_right (neg_le_abs _)
  · rw [abs_of_nonpos hx,abs_of_nonpos hy,show -x + -y = -(x+y) by ring]
    exact le_max_of_le_left (neg_le_abs _)

theorem max_E (v : V) :
    max (max |E 0 v| |E 1 v|) (max |E 2 v| |E 3 v|) = N v := by
  simp [E,two_abs,abs_mul,abs_of_nonneg q_nn,N_as_max,add_comm (q * |v.1|)]

theorem E_le (i : Fin 4) (v : V) : |E i v| ≤ N v := by
  rw [← max_E v]
  fin_cases i
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

theorem E_attain (v : V) : ∃ i, |E i v| = N v := by
  rw [← max_E v]
  rcases max_choice (max |E 0 v| |E 1 v|) (max |E 2 v| |E 3 v|) with h|h
  · rw [h]; rcases max_choice |E 0 v| |E 1 v| with g|g
    · exact ⟨0,g.symm⟩
    · exact ⟨1,g.symm⟩
  · rw [h]; rcases max_choice |E 2 v| |E 3 v| with g|g
    · exact ⟨2,g.symm⟩
    · exact ⟨3,g.symm⟩

theorem E_separate {x y : V} (hne : x ≠ y) : ∃ i, E i x ≠ E i y := by
  obtain ⟨i,hi⟩ := E_attain (x-y)
  refine ⟨i,fun h => ?_⟩
  rw [E_sub,h,sub_self,abs_zero] at hi
  exact hne (sub_eq_zero.mp ((N_eq_zero_iff _).mp hi.symm))

def p (n : ℕ) := 2*(n+1)
theorem even_p (n) : Even (p n) := ⟨n+1,by unfold p; omega⟩
theorem p_ne (n) : p n ≠ 0 := by unfold p; omega

/-- Polynomial inside the root. -/
def power (n : ℕ) (v : V) : ℝ := ∑ i, E i v ^ p n
def G (n : ℕ) (v : V) : ℝ := power n v ^ ((p n : ℝ)⁻¹)
def kappa (n : ℕ) : ℝ := (4 : ℝ) ^ ((p n : ℝ)⁻¹)

theorem power_nn (n v) : 0 ≤ power n v :=
  Finset.sum_nonneg fun _ _ => (even_p n).pow_nonneg _

theorem G_nn (n v) : 0 ≤ G n v := Real.rpow_nonneg (power_nn n v) _
theorem G_pow (n v) : G n v ^ p n = power n v :=
  Real.rpow_inv_natCast_pow (power_nn n v) (p_ne n)
theorem kappa_pow (n) : kappa n ^ p n = 4 :=
  Real.rpow_inv_natCast_pow (by norm_num : (0:ℝ) ≤ 4) (p_ne n)
theorem kappa_pos (n) : 0 < kappa n := Real.rpow_pos_of_pos (by norm_num) _

theorem N_le_G (n v) : N v ≤ G n v := by
  apply (pow_le_pow_iff_left₀ (N_nonneg v) (G_nn n v) (p_ne n)).mp
  obtain ⟨i,hi⟩ := E_attain v
  rw [← hi, (even_p n).pow_abs, G_pow]
  exact Finset.single_le_sum (f:=fun i => E i v ^ p n)
    (fun j _ => (even_p n).pow_nonneg _) (Finset.mem_univ i)

theorem G_le (n v) : G n v ≤ kappa n * N v := by
  apply (pow_le_pow_iff_left₀ (G_nn n v) (mul_nonneg (kappa_pos n).le (N_nonneg v)) (p_ne n)).mp
  rw [G_pow,mul_pow,kappa_pow]
  calc power n v
    _ ≤ ∑ _i : Fin 4, N v ^ p n := by
      apply Finset.sum_le_sum
      intro i _
      rw [← (even_p n).pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (E_le i v) _
    _ = 4 * N v ^ p n := by simp

theorem kappa_one : Tendsto kappa atTop (𝓝 1) := by
  have hp : Tendsto p atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with i hi
    unfold p
    omega
  have h : Tendsto (fun n => (p n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  unfold kappa
  simpa using ((tendsto_const_nhds (x:=(4:ℝ))).rpow h.inv_tendsto_atTop
    (Or.inl (by norm_num)))

theorem G_limit (v) : Tendsto (fun n => G n v) atTop (𝓝 (N v)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun n => N_le_G n v) (fun n => G_le n v)
  simpa using kappa_one.mul_const (N v)

theorem G_zero (n) : G n 0 = 0 :=
  le_antisymm ((G_le n 0).trans_eq (by simp)) (G_nn n _)

theorem G_pos (n) {v : V} (hv : v ≠ 0) : 0 < G n v :=
  ((N_pos_iff _).mpr hv).trans_le (N_le_G n v)

theorem G_smul (n) (t : ℝ) (x : V) : G n (t • x) = |t| * G n x := by
  have poweq : G n (t • x) ^ p n = (|t| * G n x) ^ p n := by
    rw [G_pow,mul_pow,G_pow,(even_p n).pow_abs]
    simp [power,E_smul,mul_pow,Finset.mul_sum]
  exact le_antisymm
    ((pow_le_pow_iff_left₀ (G_nn n _) (mul_nonneg (abs_nonneg t) (G_nn n x)) (p_ne n)).mp poweq.le)
    ((pow_le_pow_iff_left₀ (mul_nonneg (abs_nonneg t) (G_nn n x)) (G_nn n _) (p_ne n)).mp poweq.ge)

theorem strict_segment (n) {x y : V} (hne : x ≠ y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b = 1) :
    power n (a • x + b • y) < a * power n x + b * power n y := by
  have cv := (even_p n).strictConvexOn_pow (p_ne n)
  obtain ⟨i,hi⟩ := E_separate hne
  unfold power
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro j _
    rw [E_add,E_smul,E_smul]
    exact cv.convexOn.2 (Set.mem_univ (E j x)) (Set.mem_univ (E j y)) ha.le hb.le h
  · refine ⟨i,Finset.mem_univ _,?_⟩
    rw [E_add,E_smul,E_smul]
    exact cv.2 (Set.mem_univ (E i x)) (Set.mem_univ (E i y)) hi ha hb h

theorem unit_strict (n) {x y : V} (hx : G n x = 1) (hy : G n y = 1)
    (hne : x ≠ y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b = 1) :
    G n (a • x + b • y) < 1 := by
  have e := strict_segment n hne ha hb h
  rw [← G_pow,← G_pow n x,← G_pow n y,hx,hy,one_pow,mul_one,mul_one,h] at e
  by_contra! g
  exact (not_le.mpr e) (by simpa using pow_le_pow_left₀ zero_le_one g (p n))

theorem G_add_le (n) (x y : V) : G n (x+y) ≤ G n x + G n y := by
  by_cases hx : x = 0
  · simp [hx,G_zero]
  by_cases hy : y = 0
  · simp [hy,G_zero]
  have hp := G_pos n hx
  have hq := G_pos n hy
  let z := G n x + G n y
  have hz : 0 < z := add_pos hp hq
  let a := G n x / z
  let b := G n y / z
  let u := (G n x)⁻¹ • x
  let v := (G n y)⁻¹ • y
  have hu : G n u = 1 := by
    unfold u; rw [G_smul,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hv : G n v = 1 := by
    unfold v; rw [G_smul,abs_of_pos (inv_pos.mpr hq),inv_mul_cancel₀ hq.ne']
  have hab : a+b = 1 := by unfold a b; rw [← add_div,div_self hz.ne']
  have h : G n (a • u + b • v) ≤ 1 := by
    by_cases he : u=v
    · rw [he,← add_smul,hab,one_smul,hv]
    exact (unit_strict n hu hv he (div_pos hp hz) (div_pos hq hz) hab).le
  have he : a • u + b • v = z⁻¹ • (x+y) := by
    unfold u v a b
    rw [smul_smul,smul_smul,smul_add]
    rw [show G n x / z * (G n x)⁻¹ = z⁻¹ by field_simp,
        show G n y / z * (G n y)⁻¹ = z⁻¹ by field_simp]
  rw [he,G_smul,abs_of_pos (inv_pos.mpr hz),inv_mul_le_iff₀ hz,mul_one] at h
  exact h

theorem differentiable (n) {v : V} (hv : v ≠ 0) : DifferentiableAt ℝ (G n) v := by
  have poly : DifferentiableAt ℝ (power n) v := by
    have linear (i : Fin 4) : DifferentiableAt ℝ (E i) v := by
      unfold E
      fin_cases i <;> simp
    unfold power
    exact DifferentiableAt.fun_sum (fun i _ => (linear i).pow _)
  exact poly.rpow_const (.inl (by rw [← G_pow]; exact (pow_pos (G_pos n hv) _).ne'))

end Oct.Smooth
