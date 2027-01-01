import OctLatticeSymmetry

/-!
The two coordinate charts for unit triangles. Endpoints are included in both charts.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

def A (p : ℝ) : ℝ × ℝ := (1-q*p,p)
def B (p : ℝ) : ℝ × ℝ := (1/2-r*p,1-q/2+(1-q)*p)
def B₂ (p : ℝ) : ℝ × ℝ := (u/2-u*p,(2+r)/4+(1-u)*p)

def Small (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ q/4
def Low (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ q/2
def High (p : ℝ) : Prop := q/2 ≤ p ∧ p ≤ r/4

theorem Small.low {p : ℝ} (h : Small p) : Low p :=
  ⟨h.1,by linarith [h.2,q_pos]⟩

theorem Low.range {p : ℝ} (h : Low p) : 0 ≤ p ∧ p ≤ r/4 := by
  obtain ⟨hl,hu⟩ := h
  unfold q at hu
  exact ⟨hl,by linarith [r_hi]⟩

theorem High.range {p : ℝ} (h : High p) : 0 ≤ p ∧ p ≤ r/4 :=
  ⟨by linarith [h.1,q_pos],h.2⟩

theorem one_add_q : 1 + q = r := by unfold q; ring
theorem qr : q*r = 1-q := by unfold q; nlinarith [r_sq]
theorem qu : q*u = 1-u := by unfold q u; nlinarith [r_sq]
theorem ru : r*u = 1 := by unfold u; nlinarith [r_sq]
theorem u_lt : u < 1 := by unfold u; linarith [r_hi]
theorem u_gt : 1/2 < u := by unfold u; linarith [r_lo]

theorem on_facet {p : ℝ} (hp : p ≤ u) : p ≤ 1-q*p := by
  linarith only [mul_le_mul_of_nonneg_left hp q_nn,hp,qu]

theorem in_facet {p : ℝ} (hp : p < u) : p < 1-q*p := by
  linarith only [mul_le_mul_of_nonneg_left hp.le q_nn,hp,qu]

theorem A_unit {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ u) : N (A p) = 1 := by
  have h := on_facet hp
  simp only [A,N,abs_of_nonneg h0,abs_of_nonneg (h0.trans h),
    max_eq_left h,min_eq_right h]
  ring

theorem A_small {p : ℝ} (hp : p ≤ r/4) : p < 1-q*p :=
  in_facet (by unfold u; linarith [r_lo])

theorem B_x {p : ℝ} (hp : Low p) : 0 < (B p).1 ∧ (B p).1 < u := by
  obtain ⟨h0,h⟩ := hp
  have h' := mul_le_mul_of_nonneg_left h r_nn
  simp only [B]
  constructor
  · unfold q at h'
    nlinarith [r_sq,r_lo]
  · linarith [mul_nonneg r_nn h0, u_gt]

theorem B_y (p : ℝ) : (B p).2 = 1-q*(B p).1 := by
  simp only [B]
  linear_combination -p*qr

theorem B₂_x {p : ℝ} (hp : High p) : 0 < (B₂ p).1 ∧ (B₂ p).1 < u := by
  have h : p < 1/2 := by linarith [hp.2,r_hi]
  simp only [B₂]
  constructor
  · nlinarith only [mul_pos u_pos (sub_pos.mpr h)]
  · linarith [mul_nonneg u_pos.le hp.range.1, u_pos]

theorem B₂_y (p : ℝ) : (B₂ p).2 = 1-q*(B₂ p).1 := by
  simp only [B₂]
  have h : (2+r)/4 = 1-(1-u)/2 := by unfold u; ring
  rw [h]
  linear_combination (1/2-p)*qu

private theorem top_unit {v : ℝ × ℝ} (hx : 0 < v.1 ∧ v.1 < u)
    (hy : v.2 = 1-q*v.1) : N v = 1 := by
  have h := swap_move.norm (A v.1)
  change N (v.1,1-q*v.1) = N (A v.1) at h
  rw [← hy] at h
  exact h.trans (A_unit hx.1.le hx.2.le)

theorem low_diff (p : ℝ) : B p - A p = (-(1/2+p),1-q*(1/2+p)) := by
  apply Prod.ext <;> simp [A,B,q] <;> ring

def height (p : ℝ) := (2+r)/4-u*p

theorem high_height {p : ℝ} (hp : High p) : 0 < height p ∧ height p ≤ u := by
  have h1 := mul_le_mul_of_nonneg_right hp.1 u_pos.le
  have h2 := mul_le_mul_of_nonneg_right hp.2 u_pos.le
  have he : (2+r)/4 = (1+u)/2 := by unfold u; ring
  rw [height, he]
  constructor <;> linarith only [h1,h2,qu,ru,u_pos]

theorem high_diff (p : ℝ) : B₂ p - A p = (-(1-q*height p),height p) := by
  apply Prod.ext
  · simp only [Prod.fst_sub,A,B₂,height]
    have he : (2+r)/4 = (1+u)/2 := by unfold u; ring
    have hq : q = 2*u-1 := by unfold q u; ring
    rw [he]
    linear_combination (p-1/2)*qu + (p-1/2)*hq
  · simp [A,B₂,height]
    ring

theorem low_triangle {p : ℝ} (hp : Low p) : UnitTri (A p) (B p) := by
  have h0 := hp.1
  have h1 : p ≤ u := hp.range.2.trans (by unfold u; linarith [r_lo])
  have h2 : 1/2 + p ≤ u := by
    have hh := hp.2
    unfold q at hh
    unfold u
    linarith
  refine ⟨A_unit h0 h1, top_unit (B_x hp) (B_y p), ?_⟩
  rw [low_diff]
  exact ((flipX_move.comp swap_move).norm (A (1/2+p))).trans (A_unit (by linarith) h2)

theorem high_triangle {p : ℝ} (hp : High p) : UnitTri (A p) (B₂ p) := by
  have h1 : p ≤ u := hp.2.trans (by unfold u; linarith [r_lo])
  refine ⟨A_unit hp.range.1 h1,top_unit (B₂_x hp) (B₂_y p),?_⟩
  rw [high_diff]
  exact (flipX_move.norm (A (height p))).trans
    (A_unit (high_height hp).1.le (high_height hp).2)

private theorem det_A_pos {p : ℝ} (h : 0 ≤ p ∧ p ≤ r/4)
    {x : ℝ × ℝ} (hx : 0 < x.1 ∧ x.1 < u) (hy : x.2 = 1-q*x.1) :
    0 < det (A p) x := by
  have hxy : x.1 < x.2 := by rw [hy]; exact in_facet hx.2
  have h1 := mul_pos (sub_pos.mpr (A_small h.2)) (hx.1.trans hxy)
  have h2 := mul_nonneg h.1 (sub_nonneg.mpr hxy.le)
  simp only [det,A]
  linarith only [h1,h2]

theorem low_pos {p : ℝ} (h : Low p) : 0 < det (A p) (B p) :=
  det_A_pos h.range (B_x h) (B_y p)

theorem high_pos {p : ℝ} (h : High p) : 0 < det (A p) (B₂ p) :=
  det_A_pos h.range (B₂_x h) (B₂_y p)

theorem low_iff {p : ℝ} (h : Low p) (v : ℝ × ℝ) :
    UnitTri (A p) v ∧ 0 < det (A p) v ↔ v = B p := by
  constructor
  · rintro ⟨ht,hd⟩
    exact third_unique ht (low_triangle h) hd (low_pos h)
  · rintro rfl
    exact ⟨low_triangle h,low_pos h⟩

theorem high_iff {p : ℝ} (h : High p) (v : ℝ × ℝ) :
    UnitTri (A p) v ∧ 0 < det (A p) v ↔ v = B₂ p := by
  constructor
  · rintro ⟨ht,hd⟩
    exact third_unique ht (high_triangle h) hd (high_pos h)
  · rintro rfl
    exact ⟨high_triangle h,high_pos h⟩

end
end Oct.Lattice
