import MotionSplit
import OctLatticeFace
import Mathlib.Tactic.Module

/-! Coordinates along and across a given nondegenerate developed side.
The intersection test below will use the two projections of a pair of
points to the common side, without a global orientation convention. -/

set_option autoImplicit false
noncomputable section
open Oct.Lattice
namespace Oct.Motion

def mix {Y : Type} [AddCommGroup Y] [Module ℝ Y] (t : ℝ) (x y : Y) :=
  (1-t) • x + t • y

structure Axis (a b : XY) where
  A : XY →ₗ[ℝ] ℝ
  H : XY →ₗ[ℝ] ℝ
  base : A (b-a) = 1
  flat : H (b-a) = 0
  separates : ∀ x, A x = 0 → H x = 0 → x = 0

namespace Axis

variable {a b : XY}

theorem square_zero {x : XY} (h : sqLen x = 0) : x = 0 := by
  unfold sqLen at h
  exact Prod.ext (by change x.1 = 0; nlinarith [sq_nonneg x.2])
    (by change x.2 = 0; nlinarith [sq_nonneg x.1])

def construct (h : a ≠ b) : Axis a b := by
  let v := b-a
  have hv : sqLen v ≠ 0 := fun z => h (sub_eq_zero.mp (square_zero z)).symm
  let f : XY →ₗ[ℝ] ℝ :=
    { toFun := fun x => dot v x / sqLen v
      map_add' := by intro x y; rw [dot_add, add_div]
      map_smul' := by intro t x; simp [dot]; ring }
  let g : XY →ₗ[ℝ] ℝ :=
    { toFun := fun x => det v x
      map_add' := by intro x y; simp [det]; ring
      map_smul' := by intro t x; simp [det]; ring }
  refine ⟨f, g, ?_, ?_, ?_⟩
  · change dot v v / sqLen v = 1
    rw [show dot v v = sqLen v by simp [dot,sqLen,pow_two], div_self hv]
  · change det v v = 0
    simp [det, mul_comm]
  · intro x h₁ h₂
    change dot v x / sqLen v = 0 at h₁
    change det v x = 0 at h₂
    have eq := det_sq v x
    rw [(div_eq_zero_iff.mp h₁).resolve_right hv, h₂] at eq
    apply square_zero
    exact (mul_eq_zero.mp (show sqLen v * sqLen x = 0 by simpa using eq.symm)).resolve_left hv

variable (q : Axis a b)
def along (x : XY) := q.A (x-a)
def height (x : XY) := q.H (x-a)

theorem continuous_along : Continuous q.along :=
  q.A.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)

theorem ext {x y : XY} (u : q.along x = q.along y) (v : q.height x = q.height y) :
    x = y := by
  have := q.separates ((x-a)-(y-a))
    (by rw [map_sub]; exact sub_eq_zero.mpr u)
    (by rw [map_sub]; exact sub_eq_zero.mpr v)
  rw [sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.mp this

theorem mix_along (t : ℝ) (x y : XY) :
    q.along (mix t x y) = (1-t)*q.along x + t*q.along y := by
  unfold along mix
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  ring

theorem mix_height (t : ℝ) (x y : XY) :
    q.height (mix t x y) = (1-t)*q.height x + t*q.height y := by
  unfold height mix
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  ring

theorem foot_along (t : ℝ) : q.along (mix t a b) = t := by
  rw [q.mix_along]
  simp [along, q.base]

theorem foot_height (t : ℝ) : q.height (mix t a b) = 0 := by
  rw [q.mix_height]
  simp [height, q.flat]

/-- For two points strictly on the same side of the line, the two
crosswise segments to the opposite feet have a common off-line point. -/
theorem overlap {x y : XY} (hs : 0 < q.height x * q.height y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      mix t x (mix (q.along y) a b) = mix t (mix (q.along x) a b) y ∧
      q.height (mix t x (mix (q.along y) a b)) ≠ 0 := by
  let u := q.height x
  let v := q.height y
  have hu : u ≠ 0 := left_ne_zero_of_mul hs.ne'
  have hp : 0 < u * v := hs
  have hd : u + v ≠ 0 := by intro he; nlinarith [congrArg (u * ·) he, sq_nonneg u]
  have pos : 0 < u / (u+v) ∧ u / (u+v) < 1 := by
    rcases mul_pos_iff.mp hp with ⟨i,j⟩|⟨i,j⟩
    · exact ⟨div_pos i (add_pos i j), (div_lt_one (add_pos i j)).mpr (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg i (add_neg i j),
        (div_lt_one_of_neg (add_neg i j)).mpr (by linarith)⟩
  refine ⟨u/(u+v), pos.1.le, pos.2.le, q.ext ?_ ?_, ?_⟩
  · rw [q.mix_along, q.foot_along, q.mix_along, q.foot_along]
  · rw [q.mix_height, q.foot_height, q.mix_height, q.foot_height]
    change (1-u/(u+v))*u + u/(u+v)*0 = _ + u/(u+v)*v
    field_simp
    ring
  · rw [q.mix_height, q.foot_height, mul_zero, add_zero]
    exact mul_ne_zero (sub_pos.mpr pos.2).ne' hu

theorem cuts {x y : XY} (hs : q.height x * q.height y ≤ 0)
    (hx : q.along x ∈ Set.Icc (0:ℝ) 1) (hy : q.along y ∈ Set.Icc (0:ℝ) 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ mix t x y = mix u a b := by
  let f : ℝ → ℝ := fun t => (1-t)*q.height x + t*q.height y
  have hc : Continuous f := by unfold f; fun_prop
  have hf : 0 ∈ f '' Set.Icc (0:ℝ) 1 := by
    rcases mul_nonpos_iff.mp hs with ⟨i,j⟩|⟨i,j⟩
    · exact intermediate_value_Icc' zero_le_one hc.continuousOn (by simpa [f] using And.intro j i)
    · exact intermediate_value_Icc zero_le_one hc.continuousOn (by simpa [f] using And.intro i j)
  obtain ⟨t,⟨ht,hu⟩,he⟩ := hf
  refine ⟨t,ht,hu, q.along (mix t x y), ?_, ?_, q.ext ?_ ?_⟩
  · rw [q.mix_along]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hx.1) (mul_nonneg ht hy.1)
  · rw [q.mix_along]
    linarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left hy.2 ht]
  · rw [q.foot_along]
  · rw [q.foot_height, q.mix_height]
    exact he

end Axis
end Oct.Motion
