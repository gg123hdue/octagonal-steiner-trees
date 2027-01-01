import OctInstalled
import BridgeVerdict
import MotionConclusion

/-! The only remaining hypothesis in this intermediate theorem is the
local exclusion of contracted trivalent arms in a weak limit. The final
file discharges it once for both levels of approximation. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Reduction
open Oct.Marked Oct.Motion Oct.Extremal Oct.MST
open scoped Classical

theorem no_least (g : Arbor.Survive) : ∀ m, ¬ Least m := by
  intro m h
  obtain ⟨_,_,_,_,_,_,_,_,src,ne⟩ := obstruction g h
  exact ne src.six_or_strict

theorem disk (g : Arbor.Survive) {V : Type} [DecidableEq V] {D : Complex V}
    (poly : Polygon D) {p : V → Plane} (valid : Valid D p) (s : Finset (Label D)) :
    alpha * price (labelDist D p) s ≤ markedS D p s := by
  let q := fun i => (p i).pt
  by_contra! bad
  obtain ⟨m,h,_⟩ := least_of_bad (x:=q) (s:=s) poly valid bad
  exact no_least g m h

theorem plane (g : Arbor.Survive) (s : Finset Plane) :
    ∃ w : ℝ, IsLeast {z | TreeCost dist s z} w ∧
      ((7+Real.sqrt 2)/10)*w ≤ steiner dist s :=
  PlaneLift.classical_plane (no_least g) s

end Oct.Reduction
