import MotionWall

/-! Interpolation inside selected subsegments and uniqueness at shared
endpoints for equal-length active chords. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth
namespace Oct.Motion.Surface
variable {X V : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
  {s : Surface X V n} {C : Set X} {a b x y : X}

namespace Trace

variable (h : s.Trace a b C)

include h in
theorem cut_forward (F : X → ℝ) (hf : Continuous F) (hx : x ∈ C) (hy : y ∈ C)
    (l : F x < 0) (r : 0 < F y) (lt : s.d a x < s.d a y) :
    ∃ z ∈ C, F z = 0 ∧ z ≠ a ∧ z ≠ b := by
  let G := fun u => min (s.d a u - s.d a x) (max (s.d a u - s.d a y) (F u))
  have cg : Continuous G := ((s.continuous a).sub continuous_const).min
    (((s.continuous a).sub continuous_const).max hf)
  have hb : s.d a y ≤ s.d a b := by
    have k := h.onLine y hy
    unfold On at k
    linarith [s.nonneg y b]
  have lo : G a ≤ 0 := (min_le_left _ _).trans
    (sub_nonpos.mpr ((s.diag a).le.trans (s.nonneg _ _)))
  have hi : 0 ≤ G b := le_min (sub_nonneg.mpr (lt.le.trans hb))
    ((sub_nonneg.mpr hb).trans (le_max_left _ _))
  obtain ⟨z,hz,e⟩ := h.intermediate G cg lo hi
  have xz : s.d a x < s.d a z := by
    have le : s.d a x ≤ s.d a z := sub_nonneg.mp (e.ge.trans (min_le_left _ _))
    refine lt_of_le_of_ne le fun eq => ?_
    have t := h.injective hx hz eq
    subst z
    exact (max_lt (sub_neg.mpr lt) l).not_ge (e.ge.trans (min_le_right _ _))
  have zy : s.d a z < s.d a y := by
    have k : max (s.d a z - s.d a y) (F z) ≤ 0 :=
      (min_le_iff.mp e.le).resolve_left (sub_pos.mpr xz).not_ge
    have le := sub_nonpos.mp ((le_max_left _ _).trans k)
    refine lt_of_le_of_ne le fun eq => ?_
    have t := h.injective hz hy eq
    exact r.not_ge (t ▸ (le_max_right _ _).trans k)
  refine ⟨z,hz,?_,?_,?_⟩
  · unfold G at e
    rw [min_eq_right (((min_le_iff.mp e.le).resolve_left (sub_pos.mpr xz).not_ge).trans
      (sub_pos.mpr xz).le)] at e
    exact le_antisymm ((le_max_right _ _).trans e.le)
      ((le_max_iff.mp e.ge).resolve_left (sub_neg.mpr zy).not_ge)
  · intro e; rw [e,s.diag] at xz
    exact (s.nonneg _ _).not_gt xz
  · intro e; rw [e] at zy
    exact hb.not_gt zy

include h in
theorem cut (F : X → ℝ) (hf : Continuous F) (hx : x ∈ C) (hy : y ∈ C)
    (l : F x < 0) (r : 0 < F y) :
    ∃ z ∈ C, F z = 0 ∧ z ≠ a ∧ z ≠ b := by
  rcases lt_trichotomy (s.d a x) (s.d a y) with lt|eq|lt
  · exact h.cut_forward F hf hx hy l r lt
  · have e := h.injective hx hy eq
    exact (l.not_ge (e.symm ▸ r.le)).elim
  · obtain ⟨z,hz,e,p,q⟩ := h.cut_forward (-F) hf.neg hy hx
      (neg_neg_of_pos r) (neg_pos.mpr l) lt
    exact ⟨z,hz,neg_eq_zero.mp e,p,q⟩

end Trace

variable (s) {i j k : V} {m : X}

theorem shared_hit (free : s.Interior m) (a : s.Active i j) (b : s.Active i k)
    (eq : s.cost i j = s.cost i k)
    (p : s.On (s.label i) (s.label j) m) (q : s.On (s.label i) (s.label k) m)
    (ij : i ≠ j) (ik : i ≠ k) : j = k := by
  obtain ⟨x,y⟩ := s.arm_of_active free ij a p
  have z := (s.arm_of_active free ik b q).1
  have first := (s.arm_of_active free ij.symm (s.symmetric_active a) (s.reverse_on p)).1
  have u := s.alignment free (s.pos (free i)) (s.pos (free j)) first x p
  have v := s.alignment free (s.pos (free i)) (s.pos (free k)) first z q
  have same : s.d m (s.label j) = s.d m (s.label k) := by
    unfold On at p q
    unfold cost at eq
    linarith
  rw [same] at u
  have dev := smul_right_injective _ (inv_ne_zero (s.pos (free k)).ne') (u.symm.trans v)
  exact s.inj (s.coalesce x z (sub_right_inj.mp dev) y)

end Oct.Motion.Surface
