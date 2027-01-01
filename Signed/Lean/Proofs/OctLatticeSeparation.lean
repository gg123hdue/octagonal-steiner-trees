import OctLatticeSecants
import Mathlib.Analysis.LocallyConvex.Separation

/-!
The secant argument uses ordinary disjointness of closed segments.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Wind

def Loose (e f : Edge) : Prop :=
  Disjoint (segment ℝ e.1 e.2) (segment ℝ f.1 f.2)

def DisjointArc (E F : List Edge) : Prop :=
  ∀ e ∈ E, ∀ f ∈ F, Loose e f

theorem Loose.apart {e f : Edge} (h : Loose e f) : Apart e f := by
  have compact (x y : Vec) : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨g,u,v,a,b,c⟩ := geometric_hahn_banach_compact_closed
    (convex_segment e.1 e.2) (compact e.1 e.2)
    (convex_segment f.1 f.2) (compact f.1 f.2).isClosed h
  let n : Vec := (g (0,1),-g (1,0))
  have ev (p : Vec) : det n p = g p := by
    have hq := congrArg g (show p.1 • ((1,0):Vec) + p.2 • ((0,1):Vec) = p from
      Prod.ext (by simp) (by simp))
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hq
    simp [det,n]
    linarith
  have lt {x y : Vec} (hx : x ∈ segment ℝ e.1 e.2) (hy : y ∈ segment ℝ f.1 f.2) :
      0 < det n (y-x) := by
    rw [ev,map_sub]
    exact sub_pos.mpr ((a _ hx).trans (b.trans (c _ hy)))
  exact ⟨n,lt (left_mem_segment _ _ _) (left_mem_segment _ _ _),
    lt (left_mem_segment _ _ _) (right_mem_segment _ _ _),
    lt (right_mem_segment _ _ _) (left_mem_segment _ _ _),
    lt (right_mem_segment _ _ _) (right_mem_segment _ _ _)⟩

theorem DisjointArc.separate {E F : List Edge} (h : DisjointArc E F) : Separate E F :=
  fun e he f hf => (h e he f hf).apart

end Wind

end
end Oct.Lattice
