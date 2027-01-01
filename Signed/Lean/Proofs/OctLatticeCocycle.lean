import OctLatticeSecants

/-!
Changing positive local frames adds an integer coboundary to every turn.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Wind
variable {x y z t : Vec}

theorem opposite (x y : Vec) : count (-x) y = count x y - sgn (det x y) := by
  rcases lt_trichotomy 0 (det x y) with h|h|h
  · rw [count_opposite h]
    simp [sgn,h]
  · have g : det (-x) y = -det x y := by simp [det]; ring
    simp [count,g,← h,sgn]
  · have g : 0 < det y x := by rw [det_rev x y]; linarith
    rw [← both_neg (-x) y,neg_neg,antisymm (-y) x,count_opposite g,antisymm x y]
    rw [show sgn (det x y) = -1 by simp [sgn,h,not_lt_of_ge h.le]]
    ring

theorem opposite_r (x y : Vec) : count x (-y) = count x y - sgn (det x y) := by
  rw [← both_neg x (-y),neg_neg,opposite]

structure Map where
  f : Vec → Vec
  neg : ∀ x, f (-x) = -f x
  pos : ∀ x y, 0 < det (f x) (f y) ↔ 0 < det x y

namespace Map

def delta (F : Map) (x y : Vec) : ℤ := count (F.f x) (F.f y) - count x y

variable (F : Map)

theorem sign (x y : Vec) : sgn (det (F.f x) (F.f y)) = sgn (det x y) := by
  have g : det (F.f x) (F.f y) < 0 ↔ det x y < 0 := by
    rw [det_rev y x,det_rev (F.f y) (F.f x),neg_neg_iff_pos,neg_neg_iff_pos,F.pos]
  unfold sgn
  simp [F.pos,g]

theorem rev (x y : Vec) : F.delta y x = -F.delta x y := by
  rw [delta,delta,antisymm x y,antisymm (F.f x) (F.f y)]
  ring

theorem left (x y : Vec) : F.delta (-x) y = F.delta x y := by
  rw [delta,F.neg,opposite,opposite,F.sign,delta]
  ring

theorem right (x y : Vec) : F.delta x (-y) = F.delta x y := by
  rw [F.rev (-y),F.left,F.rev x]
  ring

theorem zero (h : det x y = 0) : F.delta x y = 0 := by
  simp only [delta,count,F.sign,h]
  simp [sgn]

theorem upper_pair (h : 0 < det t x) (k : 0 < det t y) :
    F.delta x y = F.delta t y - F.delta t x := by
  unfold delta
  rw [semicircle h k,semicircle ((F.pos _ _).mpr h) ((F.pos _ _).mpr k)]
  ring

theorem above (h : 0 < det t x) (k : det t y ≠ 0) :
    F.delta x y = F.delta t y - F.delta t x := by
  rcases lt_or_gt_of_ne k with g|g
  · have z : 0 < det t (-y) := by unfold det at *; simp; linarith
    simpa only [F.right] using F.upper_pair h z
  exact F.upper_pair h g

theorem both (h : det t x ≠ 0) (k : det t y ≠ 0) :
    F.delta x y = F.delta t y - F.delta t x := by
  rcases lt_or_gt_of_ne h with g|g
  · have z : 0 < det t (-x) := by unfold det at *; simp; linarith
    simpa only [F.left,F.right] using F.above z k
  exact F.above g k

theorem jacobi (n : t ≠ 0) (h : det t x = 0) (k : det t y = 0) : det x y = 0 := by
  have a : t.1 * det x y = x.1 * det t y - y.1 * det t x := by unfold det; ring
  have b : t.2 * det x y = x.2 * det t y - y.2 * det t x := by unfold det; ring
  rw [h,k,mul_zero,mul_zero,sub_zero] at a b
  by_contra hn
  exact n (Prod.ext ((mul_eq_zero.mp a).resolve_right hn) ((mul_eq_zero.mp b).resolve_right hn))

theorem cocycle (nt : t ≠ 0) (nx : x ≠ 0) (ny : y ≠ 0) :
    F.delta x y = F.delta t y - F.delta t x := by
  by_cases h : det t x = 0
  · by_cases k : det t y = 0
    · rw [F.zero (jacobi nt h k),F.zero h,F.zero k,sub_zero]
    have a : det y t ≠ 0 := by rw [det_rev t y]; exact neg_ne_zero.mpr k
    have b : det y x ≠ 0 := fun e => k (jacobi nx
      (by rw [det_rev t x,h,neg_zero]) (by rw [det_rev y x,e,neg_zero]))
    have e := F.both a b
    rw [F.rev t y,F.rev x y] at e
    omega
  by_cases k : det t y = 0
  · have a : det x t ≠ 0 := by rw [det_rev t x]; exact neg_ne_zero.mpr h
    have b : det x y ≠ 0 := fun e => h (jacobi ny
      (by rw [det_rev t y,k,neg_zero]) (by rw [det_rev x y,e,neg_zero]))
    have e := F.both a b
    rw [F.rev t x] at e
    omega
  exact F.both h k

end Map
end Wind

end
end Oct.Lattice
