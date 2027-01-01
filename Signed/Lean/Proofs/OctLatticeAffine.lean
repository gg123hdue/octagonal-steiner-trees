import OctLatticeCocycle

/-!
The oriented linear transition between an original and a comparison triangle.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Wind

def remap (a b c d x : Vec) : Vec :=
  (det x b / det a b) • c + (det a x / det a b) • d

variable {a b c d : Vec}

theorem remap_left (h : 0 < det a b) (c d : Vec) : remap a b c d a = c := by
  have e : det a a = 0 := by unfold det; ring
  simp [remap,e,h.ne']

theorem remap_right (h : 0 < det a b) (c d : Vec) : remap a b c d b = d := by
  have e : det b b = 0 := by unfold det; ring
  simp [remap,e,h.ne']

theorem remap_neg (a b c d x : Vec) : remap a b c d (-x) = -remap a b c d x := by
  apply Prod.ext <;> simp [remap,det] <;> ring

theorem remap_sub (a b c d x y : Vec) :
    remap a b c d (x-y) = remap a b c d x - remap a b c d y := by
  apply Prod.ext <;> simp [remap,det] <;> ring

theorem remap_det (h : 0 < det a b) (c d x y : Vec) :
    det (remap a b c d x) (remap a b c d y) = det x y * (det c d / det a b) := by
  have g (s t u v : ℝ) :
      det (s • c + t • d) (u • c + v • d) = (s*v-t*u)*det c d := by
    simp [det]; ring
  have e : det x b * det a y - det a x * det y b = det x y * det a b := by
    unfold det; ring
  rw [remap,remap,g]
  field_simp
  linear_combination det c d * e

def affine (h : 0 < det a b) (k : 0 < det c d) : Map where
  f := remap a b c d
  neg := remap_neg _ _ _ _
  pos := fun x y => by
    rw [remap_det h]
    exact mul_pos_iff_of_pos_right (div_pos k h)

end Wind

end
end Oct.Lattice
