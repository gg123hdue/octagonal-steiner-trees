import MarkedGauge
import MarkedProject
import BridgeTwigs

/-! A signed tree avoiding a chosen joint of the disk in its open
edges and branch points stays on a single side of that joint. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal
variable {V M J : Type} [DecidableEq V] {L R : Complex V} {p : V → XY} {z : V}

namespace Seam

def radiusL (h : Seam L R (dev p) z) (x : Point (L ∪ R)) :=
  pathDist L (dev p) (h.leftPoint x) (asPoint L h.lz)
def radiusR (h : Seam L R (dev p) z) (x : Point (L ∪ R)) :=
  pathDist R (dev p) (h.rightPoint x) (asPoint R h.rz)

theorem either (h : Seam L R (dev p) z) (g : Solid L (dev p)) (k : Solid R (dev p))
    (x : Point (L ∪ R)) : h.radiusL x = 0 ∨ h.radiusR x = 0 := by
  by_cases hx : x.val ∈ realization L
  · right; rw [radiusR,rightPoint,dite_eq_left hx,k.travel.refl]
  left; rw [radiusL,leftPoint,dite_eq_right hx,g.travel.refl]

theorem distance_joint (h : Seam L R (dev p) z) (g : Solid L (dev p)) (k : Solid R (dev p))
    (x : Point (L ∪ R)) :
    pathDist (L ∪ R) (dev p) x (asPoint _ h.joint) = h.radiusL x + h.radiusR x := by
  have low := h.oct_split g k x (asPoint _ h.joint)
  have close : h.leftPoint (asPoint _ h.joint) = asPoint _ h.lz := by
    rw [(h.fixes _).1,leftLabel,dite_eq_left (show h.joint.val ∈ vertices L from h.left)]
    rfl
  have far : h.rightPoint (asPoint _ h.joint) = asPoint _ h.rz := by
    rw [(h.fixes _).2,rightLabel,dite_eq_left (show h.joint.val ∈ vertices L from h.left)]
  rw [close,far] at low
  refine le_antisymm ?_ low
  refine ((h.solid g k).travel.tri _ (includePoint subset_union_left (h.leftPoint x)) _).trans ?_
  rw [add_comm (h.radiusL x)]
  exact add_le_add (h.residual g k x).1
    ((covers_sub (subset_union_left : L ⊆ L ∪ R)).short (f:=id) (g (h.leftPoint x) (asPoint L h.lz))).2

theorem crossing (h : Seam L R (dev p) z) (g : Solid L (dev p)) (k : Solid R (dev p))
    (x y : Point (L ∪ R)) (hx : h.radiusR x = 0) (hy : h.radiusL y = 0) :
    pathDist (L ∪ R) (dev p) x (asPoint _ h.joint) +
      pathDist (L ∪ R) (dev p) (asPoint _ h.joint) y ≤ pathDist (L ∪ R) (dev p) x y := by
  rw [(h.solid g k).travel.sym (asPoint _ h.joint),h.distance_joint g k,h.distance_joint g k,
    hx,hy,add_zero,zero_add]
  refine le_trans ?_ (h.oct_split g k x y)
  apply add_le_add
  · have l := g.travel.tri (h.leftPoint x) (h.leftPoint y) (asPoint _ h.lz)
    rw [show pathDist L (dev p) (h.leftPoint y) (asPoint _ h.lz) = 0 from hy,add_zero] at l
    exact l
  · have r := k.travel.tri (h.rightPoint y) (h.rightPoint x) (asPoint _ h.rz)
    rw [show pathDist R (dev p) (h.rightPoint x) (asPoint _ h.rz) = 0 from hx,add_zero,
      k.travel.sym (h.rightPoint y) (h.rightPoint x)] at r
    exact r

end Seam
end Oct.Marked
