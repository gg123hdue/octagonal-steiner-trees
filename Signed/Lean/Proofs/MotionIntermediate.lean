import MotionChain

/-! A maximal ordered selection meets every intermediate level of
a continuous real function. The proof bisects a hypothetical gap. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Motion.Surface.Trace
variable {X V : Type} [TopologicalSpace X] {n : ℕ}
  {s : Surface X V n} {a b : X} {C : Set X} (h : s.Trace a b C)

include h in
theorem fills_gap {x y : X} (hx : x ∈ C) (hy : y ∈ C) (lt : s.d a x < s.d a y)
    (gap : ∀ w ∈ C, s.d a w ≤ s.d a x ∨ s.d a y ≤ s.d a w) : False := by
  obtain ⟨z,hu,hv⟩ := s.split x y (1/2) (by norm_num) (by norm_num)
  have k := h.along x hx y hy
  have e : s.d x y = s.d a y - s.d a x :=
    (show s.d x y = |s.d a x - s.d a y| from k).trans (by
      rw [abs_of_neg (sub_neg.mpr lt)];ring)
  have hz : s.On x y z := by unfold On;rw [hu,hv];ring
  have mem : s.On a b z := by
    have t := h.onLine y hy
    unfold On at *
    linarith [s.tri a z b,s.tri a x z,s.tri z y b]
  have chosen : z ∈ C := by
    apply h.full _ mem
    intro w hw
    rcases gap w hw with v | v
    · exact s.compat_rev (s.before_compatible hz k (h.along w hw x hx) lt.le v)
    · exact s.after_compatible hz k (h.along y hy w hw) lt.le v
  rcases gap z chosen with g|g
  · linarith [s.tri a z y]
  · linarith [s.tri a x z]

variable [CompactSpace X]

include h in
theorem intermediate (F : X → ℝ) (hf : Continuous F) (l : F a ≤ 0) (r : 0 ≤ F b) :
    ∃ x ∈ C, F x = 0 := by
  let A := C ∩ {x | F x ≤ 0}
  have ca : IsCompact A := (h.closed.inter (isClosed_le hf continuous_const)).isCompact
  obtain ⟨x,hx,best⟩ := ca.exists_isMaxOn ⟨a,h.left,l⟩ (s.continuous a).continuousOn
  rcases (show F x ≤ 0 from hx.2).eq_or_lt with eq|neg
  · exact ⟨x,hx.1,eq⟩
  let B := C ∩ {y | 0 ≤ F y} ∩ {y | s.d a x ≤ s.d a y}
  have cb : IsCompact B := ((h.closed.inter (isClosed_le continuous_const hf)).inter
    (isClosed_le continuous_const (s.continuous a))).isCompact
  have xb : s.d a x ≤ s.d a b := by
    have t := h.onLine x hx.1
    unfold On at t
    linarith [s.nonneg x b]
  obtain ⟨y,hy,first⟩ := cb.exists_isMinOn ⟨b,⟨h.right,r⟩,xb⟩ (s.continuous a).continuousOn
  have lt : s.d a x < s.d a y := by
    apply lt_of_le_of_ne hy.2
    intro eq
    have e := h.injective hx.1 hy.1.1 eq
    exact neg.not_ge (e.symm ▸ (show 0 ≤ F y from hy.1.2))
  exfalso
  apply h.fills_gap hx.1 hy.1.1 lt
  intro w hw
  rcases le_total (F w) 0 with v|v
  · exact Or.inl (best (show w ∈ A from ⟨hw,v⟩))
  rcases le_total (s.d a w) (s.d a x) with u|u
  · exact Or.inl u
  exact Or.inr (first (show w ∈ B from ⟨⟨hw,v⟩,u⟩))

include h in
theorem onto (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ s.d a b) : ∃ x ∈ C, s.d a x = t := by
  obtain ⟨x,hx,eq⟩ := h.intermediate (fun x => s.d a x - t)
    ((s.continuous a).sub continuous_const) (by rw [s.diag];linarith)
    (sub_nonneg.mpr hu)
  exact ⟨x,hx,sub_eq_zero.mp eq⟩

end Oct.Motion.Surface.Trace
