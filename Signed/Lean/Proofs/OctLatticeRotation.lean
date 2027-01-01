import OctLatticeUnique

/-!
The dihedral coordinate maps. The clockwise step is the real counterpart of Disk.cw.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

def cw (v : ℝ × ℝ) : ℝ × ℝ := (u*(v.1+v.2),u*(v.2-v.1))
def turn (v : ℝ × ℝ) : ℝ × ℝ := (u*(v.1-v.2),u*(v.1+v.2))
def mirror (v : ℝ × ℝ) : ℝ × ℝ := (-v.2,-v.1)

def spin : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, v => v
  | k+1, v => cw (spin k v)

private theorem N_linear (v : ℝ × ℝ) :
    N v = (1-q)*max |v.1| |v.2| + q*(|v.1|+|v.2|) := by
  unfold N
  rcases le_total |v.1| |v.2| with h|h
  · rw [min_eq_left h,max_eq_right h]
    ring
  · rw [min_eq_right h,max_eq_left h]
    ring

private theorem max_abs (x y : ℝ) : max |x+y| |y-x| = |x|+|y| := by
  apply le_antisymm
  · apply max_le (abs_add_le _ _)
    rw [sub_eq_add_neg, add_comm]
    simpa only [abs_neg] using abs_add_le (-x) y
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact le_max_of_le_left (le_abs_self _)
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]
    exact le_max_of_le_right (by linarith [neg_le_abs (y-x)])
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    exact le_max_of_le_right (by linarith [le_abs_self (y-x)])
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    exact le_max_of_le_left (by linarith [neg_le_abs (x+y)])

private theorem add_abs (x y : ℝ) : |x+y|+|y-x| = 2 * max |x| |y| := by
  have h := max_abs (x+y) (y-x)
  rw [show x+y+(y-x) = 2*y by ring,
    show y-x-(x+y) = -(2*x) by ring,
    abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    ← mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), max_comm] at h
  exact h.symm

@[simp] theorem N_cw (v : ℝ × ℝ) : N (cw v) = N v := by
  rw [N_linear, N_linear v]
  simp only [cw, abs_mul, abs_of_pos u_pos]
  rw [← mul_max_of_nonneg _ _ u_pos.le, ← mul_add, max_abs, add_abs]
  have h1 : (1-q)*u = q := by unfold q u; nlinarith [r_sq]
  have h2 : q*u*2 = 1-q := by unfold q u; nlinarith [r_sq]
  set M := max |v.1| |v.2|
  set S := |v.1|+|v.2|
  linear_combination S*h1 + M*h2

@[simp] theorem N_mirror (v : ℝ × ℝ) : N (mirror v) = N v := by
  simp only [mirror, N, abs_neg]
  rw [max_comm, min_comm]

@[simp] theorem N_turn (v : ℝ × ℝ) : N (turn v) = N v := by
  rw [← N_cw (turn v)]
  have he : cw (turn v) = v := by
    apply Prod.ext
    · simp only [cw,turn,u]
      linear_combination v.1/2 * r_sq
    · simp only [cw,turn,u]
      linear_combination v.2/2 * r_sq
  rw [he]

@[simp] theorem N_spin (k : ℕ) (v : ℝ × ℝ) : N (spin k v) = N v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spin, N_cw, ih]

theorem cw_cw (v : ℝ × ℝ) : cw (cw v) = (v.2,-v.1) := by
  apply Prod.ext
  · simp only [cw,u]
    linear_combination v.2/2 * r_sq
  · simp only [cw,u]
    linear_combination -v.1/2 * r_sq

theorem cw_sub (v w : ℝ × ℝ) : cw (v-w) = cw v - cw w := by
  apply Prod.ext <;> simp [cw] <;> ring

theorem cw_neg (v : ℝ × ℝ) : cw (-v) = -cw v := by
  apply Prod.ext <;> simp [cw] <;> ring

theorem cw_smul (t : ℝ) (v : ℝ × ℝ) : cw (t • v) = t • cw v := by
  apply Prod.ext <;> simp [cw] <;> ring

theorem cw_dot (v w : ℝ × ℝ) : dot (cw v) (cw w) = dot v w := by
  simp only [cw,dot,u]
  linear_combination ((v.1*w.1+v.2*w.2)/2)*r_sq

theorem cw_det (v w : ℝ × ℝ) : det (cw v) (cw w) = det v w := by
  simp only [cw,det,u]
  linear_combination ((v.1*w.2-v.2*w.1)/2)*r_sq

theorem spin_sub (k : ℕ) (v w : ℝ × ℝ) : spin k (v-w) = spin k v - spin k w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spin, ih, cw_sub]; rfl

theorem spin_neg (k : ℕ) (v : ℝ × ℝ) : spin k (-v) = -spin k v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spin, ih, cw_neg]; rfl

theorem spin_smul (k : ℕ) (t : ℝ) (v : ℝ × ℝ) :
    spin k (t • v) = t • spin k v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spin, ih, cw_smul]; rfl

theorem spin_add (k : ℕ) (v w : ℝ × ℝ) : spin k (v+w) = spin k v + spin k w := by
  rw [← sub_neg_eq_add, spin_sub, spin_neg, sub_neg_eq_add]

theorem spin_det (k : ℕ) (v w : ℝ × ℝ) :
    det (spin k v) (spin k w) = det v w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spin, spin, cw_det, ih]

theorem spin_dot (k : ℕ) (v w : ℝ × ℝ) :
    dot (spin k v) (spin k w) = dot v w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spin, spin, cw_dot, ih]

theorem spin_sum (k l : ℕ) (v : ℝ × ℝ) : spin (k+l) v = spin k (spin l v) := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [Nat.succ_add, spin, ih]; rfl

theorem spin_two (v : ℝ × ℝ) : spin 2 v = (v.2,-v.1) := cw_cw v

theorem spin_four (v : ℝ × ℝ) : spin 4 v = -v := by
  rw [show 4 = 2+2 by rfl, spin_sum, spin_two, spin_two]
  rfl

theorem spin_eight (v : ℝ × ℝ) : spin 8 v = v := by
  rw [show 8 = 4+4 by rfl, spin_sum, spin_four, spin_four, neg_neg]

theorem spin_seven (v : ℝ × ℝ) : spin 7 v = turn v := by
  rw [show 7 = 1+(2+4) by rfl, spin_sum, spin_sum, spin_four, spin_two]
  change cw _ = _
  apply Prod.ext <;> simp [cw,turn,spin]
  ring

theorem mirror_mirror (v : ℝ × ℝ) : mirror (mirror v) = v := by
  simp [mirror]

theorem mirror_cw (v : ℝ × ℝ) : mirror (cw v) = spin 7 (mirror v) := by
  rw [spin_seven]
  apply Prod.ext <;> simp [cw,turn,mirror] <;> ring

theorem mirror_cancel_spin (k : ℕ) (v : ℝ × ℝ) :
    spin k (mirror (spin k v)) = mirror v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change spin (k+1) (mirror (cw (spin k v))) = _
    rw [mirror_cw, spin_sum, ← spin_sum 1 7, spin_eight, ih]

theorem mirror_spin {k : ℕ} (hk : k ≤ 8) (v : ℝ × ℝ) :
    mirror (spin k v) = spin (8-k) (mirror v) := by
  have h := congrArg (spin (8-k)) (mirror_cancel_spin k v)
  rw [← spin_sum, Nat.sub_add_cancel hk, spin_eight] at h
  exact h

end
end Oct.Lattice
