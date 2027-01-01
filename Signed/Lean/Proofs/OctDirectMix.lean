import OctNonsmooth

/-! A strict improvement for the Euclidean secondary objective on
two different directions of the same exposed octagon edge. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice
local notation "V" => (ℝ × ℝ)

def Eucl (x : V) : ℝ := Real.sqrt (dot x x)

theorem Eucl_nonneg (x : V) : 0 ≤ Eucl x := Real.sqrt_nonneg _

theorem Eucl_sq (x : V) : Eucl x ^ 2 = sqLen x := by
  have h : dot x x = sqLen x := by unfold dot sqLen; ring
  rw [Eucl, h, Real.sq_sqrt (by unfold sqLen; positivity)]

theorem Eucl_smul (a : ℝ) (x : V) : Eucl (a • x) = |a| * Eucl x := by
  have h : dot (a • x) (a • x) = a^2 * dot x x := by
    simp [dot]; ring
  rw [Eucl, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

theorem Eucl_add_lt {x y : V} (h : det x y ≠ 0) :
    Eucl (x+y) < Eucl x + Eucl y := by
  have hc : dot x y < Eucl x * Eucl y := by
    have hs : (dot x y)^2 < (Eucl x * Eucl y)^2 := by
      rw [mul_pow, Eucl_sq, Eucl_sq, ← det_sq]
      linarith [sq_pos_of_ne_zero h]
    nlinarith [mul_nonneg (Eucl_nonneg x) (Eucl_nonneg y)]
  have he : sqLen (x+y) = sqLen x + sqLen y + 2*dot x y := by
    simp [sqLen,dot]; ring
  have hl : Eucl (x+y)^2 < (Eucl x + Eucl y)^2 := by
    rw [Eucl_sq, he, add_sq, Eucl_sq, Eucl_sq]
    linarith
  nlinarith [Eucl_nonneg x, Eucl_nonneg y]

theorem Eucl_le_N (x : V) : Eucl x ≤ N x := by
  have h : Eucl x ^2 ≤ N x ^2 := by rw [Eucl_sq]; exact (N_sq_bounds x).1
  have hn : 0 ≤ N x := (add_nonneg (mul_nonneg q_nn (abs_nonneg x.1))
    (abs_nonneg x.2)).trans (N_major_y x)
  nlinarith [Eucl_nonneg x]

def mixRay (t : ℝ) : V := (-u*t,-1+(1-u)*t)

private def InSide (x : V) : Prop := x.2 ≤ x.1 ∧ x.1 ≤ 0

private theorem inSide_ray {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    InSide (mixRay t) := by
  simp only [InSide,mixRay]
  constructor
  · linarith
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr u_pos.le) ht

private theorem inSide_smul {a : ℝ} {x : V} (ha : 0 ≤ a) (hx : InSide x) :
    InSide (a • x) :=
  ⟨mul_le_mul_of_nonneg_left hx.1 ha,mul_nonpos_of_nonneg_of_nonpos ha hx.2⟩

private theorem side_N {x : V} (h : InSide x) : N x = -x.2 + q * -x.1 := by
  rw [N,abs_of_nonpos h.2,abs_of_nonpos (h.1.trans h.2),
      max_eq_right (neg_le_neg h.1),min_eq_left (neg_le_neg h.1)]

private theorem side_sum {x y : V} (hx : InSide x) (hy : InSide y) :
    N (x+y) = N x + N y := by
  rw [side_N (x:=x+y) ⟨add_le_add hx.1 hy.1,add_nonpos hx.2 hy.2⟩,
      side_N hx,side_N hy]
  simp only [Prod.fst_add,Prod.snd_add]
  ring

private theorem side_blend {x y : V} (hx : InSide x) (hy : InSide y)
    (hxy : det x y ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    N (a • x + b • y) = a * N x + b * N y ∧
    Eucl (a • x + b • y) < a * Eucl x + b * Eucl y := by
  have hd : det (a • x) (b • y) = a*b*det x y := by simp [det]; ring
  constructor
  · rw [side_sum (inSide_smul ha.le hx) (inSide_smul hb.le hy),
        N_smul,N_smul,abs_of_pos ha,abs_of_pos hb]
  · have h := Eucl_add_lt (x:=a • x) (y:=b • y)
      (hd.trans_ne (mul_ne_zero (mul_pos ha hb).ne' hxy))
    rwa [Eucl_smul,Eucl_smul,abs_of_pos ha,abs_of_pos hb] at h

private theorem exchange_pos {X Y B : V} (hx : InSide X) (hy : InSide Y)
    (hd : det X Y ≠ 0) (h₁ : 0 < det Y B) (h₂ : 0 < det X B)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < |δ| ∧ |δ| < ε ∧
      N (X + δ • B) + N (Y - δ • B) = N X + N Y ∧
      Eucl (X + δ • B) + Eucl (Y - δ • B) < Eucl X + Eucl Y := by
  let m := min (1 / det Y B) (min (1 / det X B) (ε / |det X Y|))
  have hm : 0 < m := lt_min (one_div_pos.mpr h₁)
    (lt_min (one_div_pos.mpr h₂) (div_pos he (abs_pos.mpr hd)))
  let k := m / 2
  have hk : 0 < k := half_pos hm
  have hkm : k < m := half_lt_self hm
  obtain ⟨p,q'⟩ := lt_min_iff.mp hkm
  obtain ⟨v,w⟩ := lt_min_iff.mp q'
  have a := sub_pos.mpr ((lt_div_iff₀ h₁).mp p)
  have b := sub_pos.mpr ((lt_div_iff₀ h₂).mp v)
  refine ⟨k * det X Y,abs_pos.mpr (mul_ne_zero hk.ne' hd),?_,?_⟩
  · rw [abs_mul,abs_of_pos hk]
    exact (lt_div_iff₀ (abs_pos.mpr hd)).mp w
  have e : X + (k * det X Y) • B =
      (1-k*det Y B) • X + (k*det X B) • Y := by
    ext <;> simp [det] <;> ring
  have f : Y - (k * det X Y) • B =
      (k*det Y B) • X + (1-k*det X B) • Y := by
    ext <;> simp [det] <;> ring
  obtain ⟨hN,hE⟩ := side_blend hx hy hd a (mul_pos hk h₂)
  obtain ⟨gN,gE⟩ := side_blend hx hy hd (mul_pos hk h₁) b
  rw [e,f,hN,gN]
  exact ⟨by ring, by linarith only [hE,gE]⟩

private theorem det_ray_axis {t : ℝ} (ht' : t ≤ 1)
    {s : ℝ} (hs : 0 < s) : 0 < det (s • mixRay t) (1,0) := by
  have h : 0 < 1-(1-u)*t := by
    have hu : u ≤ 1 := by unfold u; linarith [r_hi]
    nlinarith only [u_pos, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht')]
  have e : det (s • mixRay t) (1,0) = s*(1-(1-u)*t) := by
    simp [det,mixRay]; ring
  rw [e]
  exact mul_pos hs h

private theorem det_ray_diag {t : ℝ} (ht : 0 ≤ t)
    {s : ℝ} (hs : 0 < s) : 0 < det (s • mixRay t) (-(-u,u)) := by
  have e : det (s • mixRay t) (-(-u,u)) = s*u*(1+(2*u-1)*t) := by
    simp [det,mixRay]; ring
  rw [e]
  apply mul_pos (mul_pos hs u_pos)
  have h : 0 ≤ 2*u-1 := by unfold u; linarith [r_lo]
  linarith [mul_nonneg h ht]

/-- An arbitrarily small transfer along either of the two exterior
lines preserves the octagonal cost and decreases total Euclidean length. -/
theorem mix_exchange {t t' s w : ℝ} {B : V}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (ht' : 0 ≤ t') (ht1' : t' ≤ 1)
    (hs : 0 < s) (hw : 0 < w) (hne : t ≠ t')
    (hb : B = (1,0) ∨ B = (-u,u)) {ε : ℝ} (he : 0 < ε) :
    let X := s • mixRay t
    let Y := w • mixRay t'
    ∃ δ : ℝ, 0 < |δ| ∧ |δ| < ε ∧
      N (X + δ • B) + N (Y - δ • B) = N X + N Y ∧
      Eucl (X + δ • B) + Eucl (Y - δ • B) < Eucl X + Eucl Y := by
  have hx := inSide_smul hs.le (inSide_ray ht ht1)
  have hy := inSide_smul hw.le (inSide_ray ht' ht1')
  have hd : det (s • mixRay t) (w • mixRay t') ≠ 0 := by
    have e : det (s • mixRay t) (w • mixRay t') = s*w*u*(t-t') := by
      simp [det,mixRay]; ring
    rw [e]
    exact mul_ne_zero (mul_pos (mul_pos hs hw) u_pos).ne' (sub_ne_zero.mpr hne)
  rcases hb with rfl|rfl
  · exact exchange_pos hx hy hd (det_ray_axis ht1' hw) (det_ray_axis ht1 hs) he
  · obtain ⟨d,hd₀,hd₁,h⟩ := exchange_pos hx hy hd
      (det_ray_diag ht' hw) (det_ray_diag ht hs) he
    refine ⟨-d,by rwa [abs_neg],by rwa [abs_neg],?_⟩
    simpa only [neg_smul,smul_neg] using h

private theorem strict_side {a b : ℝ} (hb : 0 < b) (h : b < a) :
    a^2+b^2 < (a+q*b)^2 := by
  have hp := mul_pos (mul_pos q_pos (sub_pos.mpr h)) hb
  have e := congrArg (fun z : ℝ => z*b^2) q_sq
  nlinarith only [hp,e]

theorem Eucl_lt_N {x : V} (hx : x.1 ≠ 0) (hy : x.2 ≠ 0) (hd : |x.1| ≠ |x.2|) :
    Eucl x < N x := by
  have hs : Eucl x^2 < N x^2 := by
    rw [Eucl_sq,N,sqLen]
    rcases lt_or_gt_of_ne hd with h|h
    · rw [max_eq_right h.le,min_eq_left h.le]
      simpa only [sq_abs,add_comm (x.2^2)] using strict_side (abs_pos.mpr hx) h
    · rw [max_eq_left h.le,min_eq_right h.le]
      simpa only [sq_abs] using strict_side (abs_pos.mpr hy) h
  nlinarith [Eucl_le_N x,Eucl_nonneg x]

end Oct.Direct
