import OctMST
import OctLatticeCore
import Diagram

/-! Specialization of the finite theorem to mathlib reals. -/
set_option autoImplicit false
noncomputable section
namespace Oct
open Oct.Lattice

def alpha : ℝ := (7 + r) / 10

theorem alpha_pos : 0 < alpha := by
  unfold alpha
  have h : 0 ≤ r := Real.sqrt_nonneg _
  linarith

theorem alpha_lt_one : alpha < 1 := by
  have h : r*r = 2 := Real.mul_self_sqrt (by norm_num)
  unfold alpha
  nlinarith [sq_nonneg (r-1)]

namespace Final
open Disk

theorem from_diagram {k e m : ℕ} {s t u v cost : ℝ} {x y : Branch}
    (mode : k < 8) (d : Diagram r s t k x y e u v)
    (count : x.rim.dirs.length + y.rim.dirs.length = m)
    (measure : buildCost r s k x y e u v = 40 * cost) :
    alpha * ((m : ℝ) - 1) < cost ∨
      (cost = alpha * ((m : ℝ) - 1) ∧ m = 6 ∧ s = 1 ∧
       (k = 6 ∨ k = 7) ∧ IsModel r k x y e) := by
  have hr : r*r = 2 := Real.mul_self_sqrt (by norm_num)
  have h : allowance r x y = 40 * (alpha * ((m : ℝ) - 1)) := by
    change ((↑(x.rim.dirs.length + y.rim.dirs.length) : ℝ) - 1) * (28 + 4*r) = _
    rw [count]
    unfold alpha
    ring
  rcases Disk.six_or_strict hr (Real.sqrt_nonneg _) mode d with hlt|⟨a,b,c,d',_,e'⟩
  · exact .inl (by linarith only [h,measure,hlt])
  · exact .inr ⟨by linarith only [h,measure,d'],count.symm.trans c,a,b,e'⟩

end Final
end Oct
