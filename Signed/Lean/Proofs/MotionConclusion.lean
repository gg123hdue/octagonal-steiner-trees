import MotionTerminals
import OctObstruction
import MarkedValidity

/-! Direct interface to the cardinal-minimal disk obstruction. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Extremal Finset
open scoped Classical
namespace Oct.Motion.PlaneLift

theorem lower_of_no_least (h : ∀ m, ¬Least m) (I : Type) [DecidableEq I] :
    DiskLower I Oct.alpha := by
  intro D p g v B
  let x := fun i => (p i).pt
  change Oct.alpha * plain D B x ≤ cost D B x
  by_contra! bad
  obtain ⟨m,e,_⟩ := least_of_bad (x:=x) g (v.valid g) bad
  exact h m e

theorem network_of_no_least (h : ∀ m, ¬Least m) {s : Finset Plane}
    {K : List (Plane × Plane)} (net : Network s K) :
    Oct.alpha * terminalPrice s ≤ weight dist K :=
  network_bound Oct.alpha_pos.le (lower_of_no_least h _) net

theorem plane_of_no_least (h : ∀ m, ¬Least m) (s : Finset Plane) :
    Oct.alpha * terminalPrice s ≤ steiner dist s :=
  plane_bound Oct.alpha_pos.le (lower_of_no_least h _)

theorem classical_plane (h : ∀ m, ¬Least m) (s : Finset Plane) :
    ∃ w : ℝ, IsLeast {z | TreeCost dist s z} w ∧
      ((7+Real.sqrt 2)/10)*w ≤ steiner dist s :=
  ⟨terminalPrice s,terminal_minimum s,plane_of_no_least h s⟩

end Oct.Motion.PlaneLift
