import MarkedProject
import BridgeTwigs
import MarkedSeparate

/-! Positive pendant length is a combinatorial guard on the signed
type. In an optimal network every other node is at least that far from
the tip, even if the ambient distance is a pseudometric. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Arbor
open scoped Classical
variable {V M J X : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {A : Tree M J} {T : Mesh V} {a : Option M ↪ V}
  {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {Y : Tree.Node M J → T.Pt}

def Tips (A : Tree M J) (l : M ⊕ J → ℝ) := ∀ i, 0 < l (leafKey A i)

theorem Separate.tips (w : Separate A T a p s l Y) (many : 2 ≤ Fintype.card M) : Tips A l := by
  obtain ⟨j,h⟩ := station_exists A many
  intro i
  obtain ⟨k,link⟩ := h.at_tip i
  have dist := (Carried.of_fixed w.toFixed).distance (T.polygon.solid (dev p)) w.lo w.hi w.nonneg
    (leafKey A i)
  rw [←dist]
  have pos : 0 < pathDist T.faces (dev p) (Y (joint k)) (Y (leaf i)) := by
    rw [w.toFixed.placed]
    exact w.forks _ _
  rcases link with ⟨src,dst⟩ | ⟨src,dst⟩
  · rw [←src,←dst]
    exact pos
  · rw [←src,←dst,(T.polygon.travel (dev p)).sym]
    exact pos

end Oct.Marked
