import OctDifferential

/-! No fourth ray and no boundary junction. A negative-cone argument
avoids an appeal to angles or the cyclic order on the circle. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Select
open Oct.Pressure Oct.Smooth

structure Test (u x y z : Vec) : Prop where
  pos : 0 < dot u x
  left : dot u y < 0
  right : dot u z < 0

structure Triple (x y z u v w : Vec) : Prop where
  first : Test u x y z
  second : Test v y z x
  third : Test w z x y

variable {x y z u v w : Vec}

theorem Triple.nonflat (h : Triple x y z u v w) : Lattice.det x y ≠ 0 := by
  have he : dot u x * dot w y - dot u y * dot w x =
      Lattice.det u w * Lattice.det x y := by
    unfold dot Lattice.det
    ring
  intro hz
  rw [hz,mul_zero] at he
  linarith [mul_neg_of_pos_of_neg h.first.pos h.third.right,
    mul_pos_of_neg_of_neg h.first.left h.third.left]

theorem Triple.negative_cone (h : Triple x y z u v w) :
    ∃ a b : ℝ, a < 0 ∧ b < 0 ∧ z = a • x + b • y := by
  obtain ⟨a,b,e⟩ := coordinates h.nonflat z
  refine ⟨a,b,?_,?_,e⟩
  all_goals
    have h₁ := h.first.right
    have h₂ := h.second.left
    have h₃ := h.third.pos
    rw [e,dot_add',dot_smul',dot_smul'] at h₁ h₂ h₃
    by_contra! hn
  · rcases le_total 0 b with hb|hb
    · linarith [mul_nonpos_of_nonneg_of_nonpos hn h.third.left.le,
        mul_nonpos_of_nonneg_of_nonpos hb h.third.right.le]
    · linarith [mul_nonneg hn h.first.pos.le,
        mul_nonneg_of_nonpos_of_nonpos hb h.first.left.le]
  · rcases le_total 0 a with ha|ha
    · linarith [mul_nonpos_of_nonneg_of_nonpos ha h.third.left.le,
        mul_nonpos_of_nonneg_of_nonpos hn h.third.right.le]
    · linarith [mul_nonneg hn h.second.pos.le,
        mul_nonneg_of_nonpos_of_nonpos ha h.second.right.le]

theorem Triple.no_fourth (h : Triple x y z u v w) {p : Vec} (hx : dot p x < 0)
    (hy : dot p y < 0) (hz : dot p z < 0) : False := by
  obtain ⟨a,b,ha,hb,e⟩ := h.negative_cone
  rw [e,dot_add',dot_smul',dot_smul'] at hz
  linarith [mul_pos_of_neg_of_neg ha hx,mul_pos_of_neg_of_neg hb hy]

theorem Triple.no_half (h : Triple x y z u v w) {p : Vec} (hx : dot p x ≤ 0)
    (hy : dot p y ≤ 0) (hz : dot p z ≤ 0) : p = 0 := by
  obtain ⟨a,b,ha,hb,e⟩ := h.negative_cone
  rw [e,dot_add',dot_smul',dot_smul'] at hz
  have he : dot p x = 0 := by
    by_contra he
    linarith [mul_pos_of_neg_of_neg ha (lt_of_le_of_ne hx he),
      mul_nonneg_of_nonpos_of_nonpos hb.le hy]
  have hf : dot p y = 0 := by
    by_contra hf
    linarith [mul_pos_of_neg_of_neg hb (lt_of_le_of_ne hy hf),
      mul_nonneg_of_nonpos_of_nonpos ha.le hx]
  obtain ⟨s,t,ht⟩ := coordinates h.nonflat p
  have hzero : dot p p = 0 := by
    calc
      dot p p = dot p (s • x + t • y) := congrArg (dot p) ht
      _ = 0 := by simp [dot_add', dot_smul', he,hf]
  unfold dot at hzero
  apply Prod.ext <;> simp <;> nlinarith

theorem angles {n : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h₁ : Two n x y) (h₂ : Two n x z) (h₃ : Two n y z)
    (h₄ : Two n y x) (h₅ : Two n z x) (h₆ : Two n z y) :
    Triple x y z (grad n x) (grad n y) (grad n z) where
  first := ⟨by rw [grad_eq n hx]; exact G_pos _ hx,h₁.obtuse hx hy,h₂.obtuse hx hz⟩
  second := ⟨by rw [grad_eq n hy]; exact G_pos _ hy,h₃.obtuse hy hz,h₄.obtuse hy hx⟩
  third := ⟨by rw [grad_eq n hz]; exact G_pos _ hz,h₅.obtuse hz hx,h₆.obtuse hz hy⟩

end Oct.Select
