import OctDirectCommon

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct
open Oct.Lattice 
open scoped Classical
local notation "V" => (ℝ × ℝ)

/-- A secondary norm, using only the two axioms of a seminorm
and strictness of its triangle inequality on independent vectors. -/
structure StrictCost (H : V → ℝ) : Prop where
  hom : ∀ a : ℝ, ∀ x : V, H (a • x) = |a| * H x
  triangle : ∀ x y, H (x+y) ≤ H x + H y
  strict : ∀ {x y}, det x y ≠ 0 → H (x+y) < H x + H y

namespace StrictCost
variable {H : V → ℝ} {T : V → V}

theorem sym (h : StrictCost H) (x : V) : H (-x) = H x := by
  simpa using h.hom (-1) x

theorem change_frame (h : StrictCost H) (m : Move T) :
    StrictCost (H ∘ T) := by
  have sq (x : V) : sqLen (T x) = sqLen x := by
    simpa [sqLen,dot,pow_two] using Select.moved_dot m x x
  constructor
  · intro a x
    simp only [Function.comp_apply, m.scalar, h.hom]
  · intro x y
    simp only [Function.comp_apply,m.add_eq]
    exact h.triangle _ _
  intro x y d
  simp only [Function.comp_apply,m.add_eq]
  apply h.strict
  intro zero
  have e := det_sq (T x) (T y)
  rw [zero,Select.moved_dot m,sq,sq] at e
  nlinarith only [e,det_sq x y,sq_pos_of_ne_zero d]

end StrictCost
end Oct.Direct

#print axioms Oct.Direct.StrictCost.change_frame
