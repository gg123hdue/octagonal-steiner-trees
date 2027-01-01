import OctLatticeChange

/-!
The full dihedral and relabelling reduction to 0 ≤ p ≤ q/4.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

private theorem to_quadrant (v : ℝ × ℝ) : ∃ f, Move f ∧ f v = (|v.1|,|v.2|) := by
  rcases le_total 0 v.1 with hx|hx <;> rcases le_total 0 v.2 with hy|hy
  · exact ⟨_,Move.base,by simp [abs_of_nonneg hx,abs_of_nonneg hy]⟩
  · exact ⟨_,flipY_move,by simp [abs_of_nonneg hx,abs_of_nonpos hy]⟩
  · exact ⟨_,flipX_move,by simp [abs_of_nonpos hx,abs_of_nonneg hy]⟩
  · exact ⟨_,neg_move,by simp [abs_of_nonpos hx,abs_of_nonpos hy]; rfl⟩

private theorem to_sector (v : ℝ × ℝ) : ∃ f, Move f ∧ 0 ≤ (f v).2 ∧ (f v).2 ≤ (f v).1 := by
  obtain ⟨f,hf,h⟩ := to_quadrant v
  rcases le_total |v.2| |v.1| with hx|hx
  · exact ⟨f,hf,by rw [h]; exact abs_nonneg _,by rw [h]; exact hx⟩
  · refine ⟨_,swap_move.comp hf,?_,?_⟩
    · change 0 ≤ (f v).1
      rw [h]
      exact abs_nonneg _
    · change (f v).1 ≤ (f v).2
      rw [h]
      exact hx

def bisect (v : ℝ × ℝ) : ℝ × ℝ := ((cw v).1,-(cw v).2)

theorem bisect_move : Move bisect := flipY_move.comp cw_move

theorem bisect_A (p : ℝ) : bisect (A p) = A (u-p) := by
  apply Prod.ext
  · simp only [bisect,cw,A,u,q]
    linear_combination (1/2-p/2)*r_sq
  · simp only [bisect,cw,A,u,q]
    linear_combination -(p/2)*r_sq

theorem normalize_vector {v : ℝ × ℝ} (hv : N v = 1) :
    ∃ p f, (0 ≤ p ∧ p ≤ r/4) ∧ Move f ∧ f v = A p := by
  obtain ⟨f,hf,h0,h1⟩ := to_sector v
  have hs := (hf.norm v).trans hv
  rw [N, abs_of_nonneg (h0.trans h1), abs_of_nonneg h0, max_eq_left h1,
    min_eq_right h1] at hs
  have ha : f v = A (f v).2 := Prod.ext (by simp only [A]; linarith) rfl
  have hb : (f v).2 ≤ u := by
    have hq : r*(f v).2 ≤ 1 := by unfold q at hs; linarith
    apply le_of_mul_le_mul_left _ (show 0 < r by linarith [r_lo])
    exact hq.trans_eq ru.symm
  by_cases hu : (f v).2 ≤ r/4
  · exact ⟨_,_,⟨h0,hu⟩,hf,ha⟩
  · refine ⟨u-(f v).2,_,⟨sub_nonneg.mpr hb,by unfold u; linarith⟩,bisect_move.comp hf,?_⟩
    exact (congrArg bisect ha).trans (bisect_A _)

/-- A change from the upper chart already lands in the final interval. -/
theorem high_reduce {p : ℝ} (hp : High p) :
    Small (u*(p-q/2)) ∧
    Change (A p) (B₂ p) (A (u*(p-q/2))) (B (u*(p-q/2))) turn := by
  have hx : turn (A p - B₂ p) = A (u*(p-q/2)) := by
    apply Prod.ext
    · simp only [turn,Prod.fst_sub,Prod.snd_sub,A,B₂,u,q]
      linear_combination ((2-r)/4)*r_sq
    · simp only [turn,Prod.fst_sub,Prod.snd_sub,A,B₂,u,q]
      ring
  have hy : turn (A p) = B (u*(p-q/2)) := by
    apply Prod.ext
    · simp only [turn,A,B,u,q]
      linear_combination ((1-r)/4)*r_sq
    · simp only [turn,A,B,u,q]
      linear_combination ((3-r)/4)*r_sq
  constructor
  · refine ⟨mul_nonneg u_pos.le (sub_nonneg.mpr hp.1),?_⟩
    have hm := mul_le_mul_of_nonneg_left hp.2 u_pos.le
    have hq : q = 2*u-1 := by unfold q u; ring
    linarith only [hm,ru,qu,hq]
  · rw [← hx,← hy]
    exact Change.flip.trans (Change.swap.trans (.sym turn_move))

def phi (v : ℝ × ℝ) : ℝ × ℝ := mirror (cw v)

theorem phi_move : Move phi := mirror_move.comp cw_move

theorem low_reduce {p : ℝ} (hp : Low p) (h : q/4 ≤ p) :
    Small (q/2-p) ∧
    Change (A p) (B p) (A (q/2-p)) (B (q/2-p)) phi := by
  have hx : phi (A p-B p) = A (q/2-p) := by
    apply Prod.ext
    · simp only [phi,mirror,cw,Prod.fst_sub,Prod.snd_sub,A,B,u,q]
      linear_combination (1/4-p/2)*r_sq
    · simp only [phi,mirror,cw,Prod.fst_sub,Prod.snd_sub,A,B,u,q]
      linear_combination (-1/4-p/2)*r_sq
  have hy : phi (-B p) = B (q/2-p) := by
    apply Prod.ext
    · simp only [phi,mirror,cw,Prod.fst_neg,Prod.snd_neg,B,u,q]
      linear_combination (1/4)*r_sq
    · simp only [phi,mirror,cw,Prod.fst_neg,Prod.snd_neg,B,u,q]
      linear_combination (1/4-p)*r_sq
  constructor
  · exact ⟨sub_nonneg.mpr hp.2, by linarith⟩
  · rw [← hx,← hy]
    have hc : Change (A p) (B p) (A p - B p) ((A p - B p) - A p) (fun v => v) :=
      Change.flip.trans (Change.swap.trans Change.flip)
    rw [sub_right_comm, sub_self, zero_sub] at hc
    exact hc.trans (.sym phi_move)

private theorem normalize_positive {a b c : ℝ × ℝ} {p : ℝ}
    {f : (ℝ × ℝ) → ℝ × ℝ}
    (hp : 0 ≤ p ∧ p ≤ r/4) (hc : Change a b (A p) c f)
    (hb : UnitTri (A p) c) (hd : 0 < det (A p) c) :
    ∃ t g, Small t ∧ Change a b (A t) (B t) g := by
  rcases le_total p (q/2) with h|h
  · have hl : Low p := ⟨hp.1,h⟩
    have he := (low_iff hl _).mp ⟨hb,hd⟩
    rw [he] at hc
    rcases le_total p (q/4) with h'|h'
    · exact ⟨p,f,⟨hp.1,h'⟩,hc⟩
    · obtain ⟨hsm,hm⟩ := low_reduce hl h'
      exact ⟨_,_,hsm,hc.trans hm⟩
  · have hh : High p := ⟨h,hp.2⟩
    have he := (high_iff hh _).mp ⟨hb,hd⟩
    rw [he] at hc
    obtain ⟨hsm,hm⟩ := high_reduce hh
    exact ⟨_,_,hsm,hc.trans hm⟩

/-- From an arbitrary equilateral triangle to the one-parameter family. -/
theorem UnitTri.normalize {a b : ℝ × ℝ} (ht : UnitTri a b) :
    ∃ t g, Small t ∧ Change a b (A t) (B t) g := by
  obtain ⟨p,f,hp,hf,h⟩ := normalize_vector ht.first
  have hc : Change a b (A p) (f b) f := by rw [← h]; exact .sym hf
  have hb := hf.triangle ht
  rw [h] at hb
  rcases lt_or_gt_of_ne hb.det_ne with hd|hd
  · exact normalize_positive hp (hc.trans .flip) hb.flip (by rw [det_flip]; linarith)
  · exact normalize_positive hp hc hb hd

end
end Oct.Lattice
