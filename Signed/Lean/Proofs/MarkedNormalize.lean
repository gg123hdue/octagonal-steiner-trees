import MarkedSeparate
import MarkedEdgeLimit
import MotionScale
import OctDilation

/-! Translation and positive rescaling commute with the intrinsic
paths, the bottleneck closure and the terminal merger sum. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.MST Oct.Arbor
variable {V M J : Type} [DecidableEq V] {D : Complex V} {p q : V → XY} {c : ℝ}

theorem shrink_label (g : Polygon D) (hc : 0<c) (d : Dilate c p q) (i j : Label D) :
    labelDist D (dev q) i j ≤ c * labelDist D (dev p) i j := by
  apply (g.joined (dev p) (asPoint D i) (asPoint D j)).rescale _ hc
  intro u v
  rw [Plane.dist_def,d.diff,Lattice.N_smul,abs_of_pos hc]
  exact le_rfl

theorem shrink_level (g : Polygon D) (hc : 0<c) (d : Dilate c p q) (i j : Label D) :
    bottle (labelDist D (dev q)) i j ≤ c * bottle (labelDist D (dev p)) i j := by
  apply bottle_le (mul_nonneg hc.le (bottle_nonneg _ _ _))
  refine (reach_at (labelDist D (dev p)) i j).map id ?_
  intro x y h
  exact (shrink_label g hc d x y).trans (mul_le_mul_of_nonneg_left h hc.le)

theorem shrink_price (g : Polygon D) (hc : 0<c) (d : Dilate c p q) (s : Finset (Label D)) :
    plain D s q ≤ c * plain D s p := by
  refine (joined g p).rescale (develop D (dev q)) hc ?_ s
  intro x y
  rw [Plane.dist_def,d.diff,Lattice.N_smul,abs_of_pos hc]
  exact le_rfl

theorem rescale_label (g : Polygon D) (hc : 0<c) (d : Dilate c p q) (i j : Label D) :
    labelDist D (dev q) i j = c * labelDist D (dev p) i j :=
  le_antisymm (shrink_label g hc d i j)
    ((le_inv_mul_iff₀ hc).mp (shrink_label g (inv_pos.mpr hc) (d.rev hc) i j))

theorem rescale_level (g : Polygon D) (hc : 0<c) (d : Dilate c p q) (i j : Label D) :
    bottle (labelDist D (dev q)) i j = c * bottle (labelDist D (dev p)) i j :=
  le_antisymm (shrink_level g hc d i j)
    ((le_inv_mul_iff₀ hc).mp (shrink_level g (inv_pos.mpr hc) (d.rev hc) i j))

theorem rescale_price (g : Polygon D) (hc : 0<c) (d : Dilate c p q) (s : Finset (Label D)) :
    plain D s q = c * plain D s p :=
  le_antisymm (shrink_price g hc d s)
    ((le_inv_mul_iff₀ hc).mp (shrink_price g (inv_pos.mpr hc) (d.rev hc) s))

end Oct.Marked
