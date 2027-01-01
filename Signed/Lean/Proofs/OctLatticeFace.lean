import OctLatticeNorm

/-!
Polar vectors, comparison with Euclidean squares and strict unit chord geometry.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

def dot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2
def det (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1
def sqLen (x : ℝ × ℝ) : ℝ := x.1^2 + x.2^2

theorem dot_sub (f x y : ℝ × ℝ) : dot f (x-y) = dot f x - dot f y := by
  simp [dot]
  ring

theorem dot_add (f x y : ℝ × ℝ) : dot f (x+y) = dot f x + dot f y := by
  simp [dot]
  ring

theorem dot_neg (f x : ℝ × ℝ) : dot f (-x) = -dot f x := by
  simp [dot]
  ring

theorem det_sq (x y : ℝ × ℝ) :
    det x y ^ 2 + dot x y ^ 2 = sqLen x * sqLen y := by
  unfold det dot sqLen
  ring

theorem det_le_sq (x y : ℝ × ℝ) :
    det x y ^ 2 ≤ sqLen x * sqLen y := by
  linarith [det_sq x y, sq_nonneg (dot x y)]

def Polar (g : ℝ × ℝ) : Prop := ∀ v, dot g v ≤ N v

private theorem mul_bound {a t : ℝ} (h : |a| ≤ t) (x : ℝ) : a * x ≤ t * |x| := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem polar_x {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ q) : Polar (a,b) := by
  intro v
  apply le_trans _ (N_major_x v)
  simpa only [one_mul, dot] using add_le_add (mul_bound ha v.1) (mul_bound hb v.2)

theorem polar_y {a b : ℝ} (ha : |a| ≤ q) (hb : |b| ≤ 1) : Polar (a,b) := by
  intro v
  apply le_trans _ (N_major_y v)
  simpa only [one_mul, dot] using add_le_add (mul_bound ha v.1) (mul_bound hb v.2)

theorem sign_witness (x : ℝ) : ∃ a : ℝ, |a| = 1 ∧ a*x = |x| := by
  rcases le_total 0 x with hx|hx
  · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg hx]⟩
  · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos hx]⟩

theorem norming (v : ℝ × ℝ) : ∃ g, Polar g ∧ dot g v = N v := by
  obtain ⟨a,ha,ax⟩ := sign_witness v.1
  obtain ⟨b,hb,by'⟩ := sign_witness v.2
  rw [N_as_max]
  rcases le_total (|v.1| + q * |v.2|) (q * |v.1| + |v.2|) with h|h
  · refine ⟨(q*a,b),polar_y ?_ hb.le,?_⟩
    · rw [abs_mul, ha, mul_one, abs_of_nonneg q_nn]
    · change q*a*v.1 + b*v.2 = _
      rw [mul_assoc, ax, by', max_eq_right h]
  · refine ⟨(a,q*b),polar_x ha.le ?_,?_⟩
    · rw [abs_mul, hb, mul_one, abs_of_nonneg q_nn]
    · change a*v.1 + q*b*v.2 = _
      rw [mul_assoc, ax, by', max_eq_left h]

private theorem sq_comparison {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    x^2+y^2 ≤ (x+q*y)^2 ∧ (x+q*y)^2 ≤ 6/5 * (x^2+y^2) := by
  constructor
  · have hp := mul_nonneg (mul_nonneg q_nn (sub_nonneg.mpr h)) hy
    have he := congrArg (fun z : ℝ => z*y^2) q_sq
    nlinarith only [hp,he]
  · have hq : q^2 ≤ 1/5 := by
      have hl : 2/5 < q := by unfold q; linarith [r_lo]
      linarith [q_sq]
    have hb := mul_le_mul_of_nonneg_right hq (add_nonneg (sq_nonneg x) (sq_nonneg y))
    nlinarith only [hb, sq_nonneg (q*x-y)]

theorem N_sq_bounds (x : ℝ × ℝ) :
    sqLen x ≤ N x ^ 2 ∧ N x ^ 2 ≤ 6/5 * sqLen x := by
  unfold sqLen N
  rcases le_total |x.2| |x.1| with h|h
  · rw [max_eq_left h, min_eq_right h]
    simpa only [sq_abs] using sq_comparison (abs_nonneg x.2) h
  · rw [max_eq_right h, min_eq_left h, add_comm (x.1^2)]
    simpa only [sq_abs] using sq_comparison (abs_nonneg x.1) h

theorem unit_sq_bounds {x : ℝ × ℝ} (hx : N x = 1) :
    5/6 ≤ sqLen x ∧ sqLen x ≤ 1 := by
  obtain ⟨hl,hu⟩ := N_sq_bounds x
  rw [hx] at hl hu
  constructor <;> linarith

/-- Endpoints of a unit chord cannot belong to the same supporting face. -/
theorem unit_sum_lt {x y : ℝ × ℝ} (hx : N x = 1) (hy : N y = 1)
    (hd : N (x-y) = 1) : N (x+y) < 2 := by
  have hpar : sqLen (x+y) + sqLen (x-y) = 2*sqLen x + 2*sqLen y := by
    simp [sqLen]
    ring
  have h : N (x+y) ^ 2 < 4 := by
    linarith [(unit_sq_bounds hx).2, (unit_sq_bounds hy).2,
      (unit_sq_bounds hd).1, (N_sq_bounds (x+y)).2]
  nlinarith [sq_nonneg (N (x+y)-2)]

/-- A unit triangle is never collinear. -/
theorem unit_det_ne {x y : ℝ × ℝ} (hx : N x = 1) (hy : N y = 1)
    (hd : N (x-y) = 1) : det x y ≠ 0 := by
  have he : 2*dot x y = sqLen x + sqLen y - sqLen (x-y) := by
    simp [dot,sqLen]
    ring
  obtain ⟨hx1,hx2⟩ := unit_sq_bounds hx
  obtain ⟨hy1,hy2⟩ := unit_sq_bounds hy
  obtain ⟨hd1,hd2⟩ := unit_sq_bounds hd
  have h1 : 0 ≤ dot x y := by linarith
  have h2 : dot x y ≤ 7/12 := by linarith
  have h3 := mul_le_mul hx1 hy1 (by norm_num) (by linarith)
  have h4 := mul_le_mul h2 h2 h1 (by norm_num)
  intro hz
  have hh := det_sq x y
  rw [hz] at hh
  nlinarith only [hh,h3,h4]

end
end Oct.Lattice
