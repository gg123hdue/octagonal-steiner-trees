import OctDirectMix

/-! Local rerouting at a cross and its eastern neighbor.
All vectors are link displacements in a single rotated frame. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice
local notation "V" => (ℝ × ℝ)

private theorem cross_axis {a : ℝ} (ha : 0 ≤ a) : N (a,0) = a := by
  simp [N,abs_of_nonneg ha,ha]

private theorem cross_diag {t : ℝ} (ht : 0 ≤ t) : N (t,t) = (1+q)*t := by
  simp [N,abs_of_nonneg ht]; ring

private theorem cross_down {t : ℝ} (ht : 0 ≤ t) : N (t,-t) = (1+q)*t := by
  simp [N,abs_of_nonneg ht]; ring

private theorem cross_upper {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    N (x,y) = y + q*x := by
  rw [N,abs_of_nonneg hx,abs_of_nonneg (hx.trans hy),
    max_eq_right hy,min_eq_left hy]

private theorem cross_north {t a : ℝ} (ht : 0 < t) (ha : 2*t < a) :
    N (-t,a-t) = a-t+q*t := by
  have h : t ≤ a-t := by linarith
  simp only [N,abs_neg,abs_of_pos ht,abs_of_pos (ht.trans_le h),
    max_eq_right h,min_eq_left h]

/-- A northward link and an upper link strictly inside the north cone
allow a strict decrease in octagonal length. The lower link is arbitrary. -/
theorem cross_shorter {e a x y t : ℝ} (z : V)
    (ht : 0 < t) (he : 2*t < e) (ha : 2*t < a)
    (hx : 0 ≤ x) (hy : 2*t < y-x) :
    N (-t,a-t) + N (t,t) + N (e-2*t,0) + N (x+t,y-t) + N (z+(t,-t)) <
    N (0,a) + N (e,0) + N (x,y) + N z := by
  have hz := N_add_le z (t,-t)
  rw [cross_down ht.le] at hz
  rw [cross_north ht ha,cross_diag ht.le,cross_axis (sub_pos.mpr he).le,
      cross_upper (add_nonneg hx ht.le) (by linarith),
      cross_upper le_rfl (by linarith),cross_axis (by linarith),
      cross_upper hx (by linarith)]
  have hq : q < 1/2 := by unfold q; linarith [r_hi]
  linarith only [hz,mul_neg_of_neg_of_pos (sub_neg.mpr hq) ht]

private theorem diag_length {b : ℝ} (hb : 0 ≤ b) : Eucl (b,b) = b*r := by
  have h : Eucl (b,b)^2 = (b*r)^2 := by
    rw [Eucl_sq,mul_pow,r_sq,sqLen]; dsimp; ring
  nlinarith [Eucl_nonneg (b,b),mul_nonneg hb r_nn]

private theorem axis_length {a : ℝ} (ha : 0 ≤ a) : Eucl (0,a) = a := by
  rw [Eucl]
  simp [dot,← sq,Real.sqrt_sq ha]

/-- For two diagonal arms the primary cost is constant, and the
secondary cost decreases. The unchanged east link cancels. -/
theorem cross_diagonal {a b c t : ℝ} (ht : 0 < t) (ha : 2*t < a)
    (hb : t < b) (hc : 2*t < c) :
    N (-t,a-t) + N (t,t) + N (b-t,b-t) + N (c-t,-c-t) =
      N (0,a) + N (b,b) + N (c,-c) ∧
    Eucl (-t,a-t) + Eucl (t,t) + Eucl (b-t,b-t) + Eucl (c-t,-c-t) <
      Eucl (0,a) + Eucl (b,b) + Eucl (c,-c) := by
  have hp : 0 < c := by linarith
  have hN : N (c-t,-c-t) = c+t + q*(c-t) := by
    have g : 0 ≤ c-t := by linarith
    simp only [N,abs_of_nonneg g,abs_of_nonpos (by linarith : -c-t ≤ 0),
      max_eq_right (by linarith : c-t ≤ -(-c-t)),
      min_eq_left (by linarith : c-t ≤ -(-c-t))]
    ring
  constructor
  · rw [cross_north ht ha,cross_diag ht.le,cross_diag (sub_pos.mpr hb).le,hN,
        cross_upper le_rfl (by linarith),cross_diag (ht.trans hb).le,cross_down hp.le]
    ring
  · have hn : Eucl (-t,a-t) < a - t/2 := by
      have hs : Eucl (-t,a-t)^2 < (a-t/2)^2 := by
        rw [Eucl_sq,sqLen]; dsimp
        nlinarith [mul_pos ht (sub_pos.mpr ha)]
      nlinarith [Eucl_nonneg (-t,a-t)]
    have hd : Eucl (c-t,-c-t) < Eucl (c,-c) + t/2 := by
      have hroot : c ≤ Eucl (c,-c) := by
        have hsq := Eucl_sq (c,-c)
        simp only [sqLen] at hsq
        nlinarith [Eucl_nonneg (c,-c)]
      have hs : Eucl (c-t,-c-t)^2 < (Eucl (c,-c)+t/2)^2 := by
        rw [Eucl_sq,add_sq,Eucl_sq,sqLen,sqLen]
        dsimp
        nlinarith [mul_pos ht (show 0 < Eucl (c,-c)-2*t by linarith)]
      nlinarith [Eucl_nonneg (c-t,-c-t),Eucl_nonneg (c,-c)]
    rw [axis_length (by linarith),diag_length ht.le,
        diag_length (sub_pos.mpr hb).le,diag_length (ht.trans hb).le]
    exact (add_lt_add (add_lt_add_left (add_lt_add_left hn (t*r)) ((b-t)*r)) hd).trans_eq
      (by ring)

end Oct.Direct
