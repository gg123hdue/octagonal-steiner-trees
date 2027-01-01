import OctLatticeCore
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The octagonal norm in the original Cartesian coordinates.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

theorem r_sq : r^2 = 2 := Real.sq_sqrt (by norm_num)
theorem r_nn : 0 ≤ r := Real.sqrt_nonneg _
theorem r_lo : (141 : ℝ) / 100 < r := by nlinarith [r_sq, r_nn]
theorem r_hi : r < 142 / 100 := by nlinarith [r_sq]
theorem q_sq : q^2 + 2*q = 1 := by unfold q; nlinarith [r_sq]
theorem q_pos : 0 < q := by unfold q; linarith [r_lo]
theorem q_nn : 0 ≤ q := q_pos.le
theorem q_lt : q < 1 := by unfold q; linarith [r_hi]
theorem u_pos : 0 < u := by unfold u; linarith [r_lo]

theorem N_as_max (v : ℝ × ℝ) :
    N v = max (|v.1| + q * |v.2|) (q * |v.1| + |v.2|) := by
  unfold N
  rcases le_total |v.2| |v.1| with h|h
  · rw [max_eq_left h, min_eq_right h]
    symm
    apply max_eq_left
    linarith [mul_nonneg (sub_nonneg.mpr q_lt.le) (sub_nonneg.mpr h)]
  · rw [max_eq_right h, min_eq_left h, add_comm]
    symm
    apply max_eq_right
    linarith [mul_nonneg (sub_nonneg.mpr q_lt.le) (sub_nonneg.mpr h)]

theorem N_major_x (v : ℝ × ℝ) : |v.1| + q * |v.2| ≤ N v := by
  rw [N_as_max]
  exact le_max_left _ _

theorem N_major_y (v : ℝ × ℝ) : q * |v.1| + |v.2| ≤ N v := by
  rw [N_as_max]
  exact le_max_right _ _

theorem fst_le_N (v : ℝ × ℝ) : |v.1| ≤ N v :=
  (le_add_of_nonneg_right (mul_nonneg q_nn (abs_nonneg v.2))).trans (N_major_x v)

theorem snd_le_N (v : ℝ × ℝ) : |v.2| ≤ N v :=
  (le_add_of_nonneg_left (mul_nonneg q_nn (abs_nonneg v.1))).trans (N_major_y v)

theorem N_nonneg (v : ℝ × ℝ) : 0 ≤ N v := (abs_nonneg _).trans (fst_le_N v)

@[simp] theorem N_zero : N 0 = 0 := by simp [N]

theorem N_eq_zero_iff (v : ℝ × ℝ) : N v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have x := (fst_le_N v).trans_eq h
    have y := (snd_le_N v).trans_eq h
    exact Prod.ext (abs_eq_zero.mp (le_antisymm x (abs_nonneg _)))
      (abs_eq_zero.mp (le_antisymm y (abs_nonneg _)))
  · rintro rfl
    exact N_zero

theorem N_pos_iff (v : ℝ × ℝ) : 0 < N v ↔ v ≠ 0 := by
  constructor
  · intro h he
    exact (ne_of_gt h) ((N_eq_zero_iff v).mpr he)
  · intro h
    exact lt_of_le_of_ne (N_nonneg v) (fun he => h ((N_eq_zero_iff v).mp he.symm))

@[simp] theorem N_neg (v : ℝ × ℝ) : N (-v) = N v := by
  change N (-v.1, -v.2) = N v
  simp [N]

theorem N_sub_comm (v w : ℝ × ℝ) : N (v - w) = N (w - v) := by
  rw [← N_neg (v - w), neg_sub]

theorem N_smul (t : ℝ) (v : ℝ × ℝ) : N (t • v) = |t| * N v := by
  change N (t*v.1,t*v.2) = |t| * N v
  simp only [N, abs_mul]
  rw [← mul_max_of_nonneg _ _ (abs_nonneg t), ← mul_min_of_nonneg _ _ (abs_nonneg t)]
  ring

theorem N_add_le (v w : ℝ × ℝ) : N (v + w) ≤ N v + N w := by
  change N (v.1+w.1, v.2+w.2) ≤ _
  rw [N_as_max]
  apply max_le
  · change |v.1+w.1| + q * |v.2+w.2| ≤ _
    linarith [abs_add_le v.1 w.1,
      mul_le_mul_of_nonneg_left (abs_add_le v.2 w.2) q_nn, N_major_x v, N_major_x w]
  · change q * |v.1+w.1| + |v.2+w.2| ≤ _
    linarith [abs_add_le v.2 w.2,
      mul_le_mul_of_nonneg_left (abs_add_le v.1 w.1) q_nn, N_major_y v, N_major_y w]

end
end Oct.Lattice
