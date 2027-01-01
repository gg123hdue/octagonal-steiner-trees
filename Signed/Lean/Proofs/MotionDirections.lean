import OctLatticeFace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Exact octagonal directions. The constant balanced forces recover
length. The rotating balanced forms recover the first-order transverse
coordinate of a mixed tree. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Motion
open Oct.Lattice

abbrev Colour := Fin 3

def ray (t : ℝ) : Colour → ℝ × ℝ
  | 0 => (1,0)
  | 1 => (-u,u)
  | _ => (-t*u, -1+(1-u)*t)

def force : Colour → ℝ × ℝ
  | 0 => (1,q^2)
  | 1 => (r-2,2*q)
  | _ => (-q,-1)

/-- The scaled quarter turns, written without division. -/
def normal (t : ℝ) : Colour → ℝ × ℝ
  | 0 => (0,1+q*t)
  | 1 => (-1+(1-u)*t,-1+(1-u)*t)
  | _ => (1-(1-u)*t,-t*u)

def Balanced (g : Colour → ℝ × ℝ) : Prop := g 0 + g 1 + g 2 = 0

theorem force_balanced : Balanced force := by
  apply Prod.ext
  · simp [force, q]; ring
  · simpa [force, sub_eq_add_neg] using sub_eq_zero.mpr q_sq

theorem normal_balanced (t : ℝ) : Balanced (normal t) := by
  apply Prod.ext <;> simp [normal, q, u]; ring

theorem balance_permute {g : Colour → ℝ × ℝ} (h : Balanced g)
    (i j k : Colour) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    g i + g j + g k = 0 := by
  unfold Balanced at h
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact False.elim (a rfl) | exact False.elim (b rfl) | exact False.elim (c rfl)
          | exact (show _ = g 0 + g 1 + g 2 by ac_rfl).trans h

theorem q_mul_u : q*u = 1-u := by
  unfold q u
  linear_combination r_sq / 2

theorem ray_unit {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (c : Colour) : N (ray t c) = 1 := by
  fin_cases c
  · norm_num [ray, N]
  · simp [ray, N, abs_of_pos u_pos]
    linarith [q_mul_u]
  · have h : 0 ≤ t*u := mul_nonneg h0 u_pos.le
    have k : t*u ≤ 1-(1-u)*t := by linarith
    change max (abs (-t*u)) (abs (-1+(1-u)*t)) + q * min (abs (-t*u)) (abs (-1+(1-u)*t)) = 1
    rw [neg_mul, abs_neg, abs_of_nonneg h,
      abs_of_nonpos (by linarith : -1+(1-u)*t ≤ 0), max_eq_right (by linarith),
      min_eq_left (by linarith)]
    linear_combination t*q_mul_u

theorem ray_ne_zero (t : ℝ) (c : Colour) : ray t c ≠ 0 := by
  fin_cases c
  · simp [ray]
  · simp [ray, u_pos.ne']
  · intro h
    have h' : -t*u = 0 := congrArg Prod.fst h
    have ht := neg_eq_zero.mp ((mul_eq_zero.mp h').resolve_right u_pos.ne')
    subst t
    simp [ray] at h

theorem force_eval (t : ℝ) (c : Colour) : dot (force c) (ray t c) = 1 := by
  fin_cases c
  · simp [force, ray, dot]
  · simp [force, ray, dot, q, u]
    linear_combination r_sq / 2
  · simp [force, ray, dot]
    linear_combination t*q_mul_u

theorem normal_eval (s t : ℝ) (c : Colour) :
    dot (normal s c) (ray t c) = if c = 2 then -u*(t-s) else 0 := by
  fin_cases c <;> norm_num [normal, ray, dot]; ring

theorem ray_affine (s t : ℝ) (c : Colour) :
    ray t c = ray s c + (t-s) • (ray 1 c - ray 0 c) := by
  fin_cases c <;> ext <;> simp [ray] <;> ring

theorem ray_transverse {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (i j : Colour) (hij : i ≠ j) : det (ray t i) (ray t j) ≠ 0 := by
  have d01 : det (ray t 0) (ray t 1) ≠ 0 := by simp [det, ray]
  have d02 : det (ray t 0) (ray t 2) ≠ 0 := by
    have ht : 0 < 1-u := by unfold u; linarith [r_hi]
    have hp := mul_le_of_le_one_right ht.le h1
    simp [det, ray]
    linarith [u_pos]
  have d12 : det (ray t 1) (ray t 2) ≠ 0 := by
    have he : det (ray t 1) (ray t 2) = u*(1+q*t) := by
      simp [det, ray, q, u]
      ring
    rw [he]
    exact (mul_pos u_pos (by linarith [mul_nonneg q_nn h0])).ne'
  have flip : ∀ a b, det a b ≠ 0 → det b a ≠ 0 := by
    intro a b h he
    apply h
    unfold det at *
    linarith
  fin_cases i <;> fin_cases j <;>
    first | exact False.elim (hij rfl) | exact d01 | exact d02 | exact d12
          | exact flip _ _ d01 | exact flip _ _ d02 | exact flip _ _ d12

theorem stationary_fork {x a b : ℝ × ℝ} {s t : ℝ}
    (h : det a b ≠ 0) (ha : s • a = x) (hb : t • b = x) : x = 0 := by
  have he : s * det a b = 0 := by
    calc
      _ = det (s • a) b := by simp [det]; ring
      _ = 0 := by rw [ha, ← hb]; simp [det]; ring
  rw [← ha, (mul_eq_zero.mp he).resolve_right h, zero_smul]

end Oct.Motion
