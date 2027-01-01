import OctStrictCost

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct.Tie
open Oct.Lattice 
open scoped Classical
local notation "V" => (ℝ × ℝ)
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

variable {H : V → ℝ}

private theorem side_blend (cost : StrictCost H) {x y : V} (hx : InSide x) (hy : InSide y)
    (hxy : det x y ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    N (a • x + b • y) = a * N x + b * N y ∧
    H (a • x + b • y) < a * H x + b * H y := by
  have hd : det (a • x) (b • y) = a*b*det x y := by simp [det]; ring
  constructor
  · rw [side_sum (inSide_smul ha.le hx) (inSide_smul hb.le hy),
        N_smul,N_smul,abs_of_pos ha,abs_of_pos hb]
  · have h := cost.strict (x:=a • x) (y:=b • y)
      (hd.trans_ne (mul_ne_zero (mul_pos ha hb).ne' hxy))
    rwa [cost.hom,cost.hom,abs_of_pos ha,abs_of_pos hb] at h

private theorem exchange_pos (cost : StrictCost H) {X Y B : V} (hx : InSide X) (hy : InSide Y)
    (hd : det X Y ≠ 0) (h₁ : 0 < det Y B) (h₂ : 0 < det X B)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < |δ| ∧ |δ| < ε ∧
      N (X + δ • B) + N (Y - δ • B) = N X + N Y ∧
      H (X + δ • B) + H (Y - δ • B) < H X + H Y := by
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
  obtain ⟨hN,hE⟩ := side_blend cost hx hy hd a (mul_pos hk h₂)
  obtain ⟨gN,gE⟩ := side_blend cost hx hy hd (mul_pos hk h₁) b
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
lines preserves the octagonal cost and decreases total secondary length. -/
theorem mix_exchange (cost : StrictCost H) {t t' s w : ℝ} {B : V}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (ht' : 0 ≤ t') (ht1' : t' ≤ 1)
    (hs : 0 < s) (hw : 0 < w) (hne : t ≠ t')
    (hb : B = (1,0) ∨ B = (-u,u)) {ε : ℝ} (he : 0 < ε) :
    let X := s • mixRay t
    let Y := w • mixRay t'
    ∃ δ : ℝ, 0 < |δ| ∧ |δ| < ε ∧
      N (X + δ • B) + N (Y - δ • B) = N X + N Y ∧
      H (X + δ • B) + H (Y - δ • B) < H X + H Y := by
  have hx := inSide_smul hs.le (inSide_ray ht ht1)
  have hy := inSide_smul hw.le (inSide_ray ht' ht1')
  have hd : det (s • mixRay t) (w • mixRay t') ≠ 0 := by
    have e : det (s • mixRay t) (w • mixRay t') = s*w*u*(t-t') := by
      simp [det,mixRay]; ring
    rw [e]
    exact mul_ne_zero (mul_pos (mul_pos hs hw) u_pos).ne' (sub_ne_zero.mpr hne)
  rcases hb with rfl|rfl
  · exact exchange_pos cost hx hy hd (det_ray_axis ht1' hw) (det_ray_axis ht1 hs) he
  · obtain ⟨d,hd₀,hd₁,h⟩ := exchange_pos cost hx hy hd
      (det_ray_diag ht' hw) (det_ray_diag ht hs) he
    refine ⟨-d,by rwa [abs_neg],by rwa [abs_neg],?_⟩
    simpa only [neg_smul,smul_neg] using h

end Oct.Direct.Tie
#print axioms Oct.Direct.Tie.mix_exchange
