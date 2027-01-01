import OctLatticeOrbit
import OctLatticeBranches

/-!
A canonical strictly convex comparison polygon, with vertices on a parabola.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Wind

def mark (i : ℕ) : Vec := (i,(i:ℝ)^2)
def tangent (i : ℕ) : Vec := (1,2*(i:ℝ))
def high (i : ℕ) (x : Vec) : Prop := 0 < det (tangent i) (x-mark i)

variable {i j k : ℕ} {o : Vec}

theorem above {i j : ℕ} (ne : i ≠ j) : high i (mark j) := by
  have h : (j:ℝ) ≠ i := by exact_mod_cast ne.symm
  have e : det (tangent i) (mark j-mark i) = ((j:ℝ)-i)^2 := by
    simp [det,tangent,mark]
    ring
  rw [high,e]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr h)

theorem mark_det (i j k : ℕ) : det (mark j-mark i) (mark k-mark i) =
    ((j:ℝ)-i) * ((k:ℝ)-i) * ((k:ℝ)-j) := by
  simp [det,mark]
  ring

theorem distinct_det (a : i ≠ j) (b : j ≠ k) (c : k ≠ i) :
    det (mark j-mark i) (mark k-mark i) ≠ 0 := by
  rw [mark_det]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast a.symm))
    (sub_ne_zero.mpr (by exact_mod_cast c))) (sub_ne_zero.mpr (by exact_mod_cast b.symm))

theorem asc (h : i < j) (g : j < k) : 0 < det (mark j-mark i) (mark k-mark i) := by
  rw [mark_det]
  exact mul_pos (mul_pos (sub_pos.mpr (by exact_mod_cast h))
    (sub_pos.mpr (by exact_mod_cast h.trans g))) (sub_pos.mpr (by exact_mod_cast g))

theorem cyclic (a b c : Vec) : det (b-a) (c-a) = det (c-b) (a-b) := by
  simp [det]
  ring

theorem ccw_of_around (h : Around i j k) :
    0 < det (mark j-mark i) (mark k-mark i) := by
  rcases h with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩
  · exact asc h g
  · rw [cyclic]; exact asc h g
  · rw [← cyclic]; exact asc h g

theorem around_of_ccw (h : 0 < det (mark j-mark i) (mark k-mark i)) :
    Around i j k := by
  by_contra hn
  have ne (a b c : ℕ) (h : 0 < det (mark b-mark a) (mark c-mark a)) : a ≠ b := by
    intro e
    simp [e,det] at h
  have ab := ne i j k h
  have bc := ne j k i (by rw [← cyclic]; exact h)
  have ca := ne k i j (by rw [cyclic]; exact h)
  have opp : Around i k j := by unfold Around at *; omega
  have e := ccw_of_around opp
  rw [det_rev] at e
  linarith

end Wind

end
end Oct.Lattice
