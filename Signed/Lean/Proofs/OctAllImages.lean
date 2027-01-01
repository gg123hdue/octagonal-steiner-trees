import OctEveryMinimum
import OctDirectConnected

/-! Full image classification in the connected-set problem. Neither
compactness nor measurability is required of the competitor. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace Oct
open Marked Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Direct Finset MeasureTheory
open scoped Classical ENNReal
variable {s : Finset Plane} {C : Set Plane}

theorem every_connected (two : 2 ≤ s.card) (eq : Exact s) :
    ConnectedOpt s C ↔ StandardImage s C :=
  connected_iff Unfold.full_rule two eq

theorem compact_at_equality (two : 2 ≤ s.card) (eq : Exact s)
    (h : ConnectedOpt s C) : IsCompact C :=
  connected_compact Unfold.full_rule two eq h

theorem finitely_many_connected (two : 2 ≤ s.card) (eq : Exact s) :
    Set.Finite {C : Set Plane | ConnectedOpt s C} :=
  finite_connected Unfold.full_rule two eq

theorem image_criterion (two : 2 ≤ s.card) (eq : Exact s) :
    C ∈ candidates s ↔ ConnectedOpt s C :=
  mem_candidates.trans (every_connected two eq).symm

theorem connected_sharp_iff (two : 2 ≤ s.card) :
    (IsConnected C ∧ ↑s ⊆ C ∧
      μH[1] C = ENNReal.ofReal (((7+Real.sqrt 2)/10) * terminalPrice s)) ↔
    ∃ A P, Layout s A P ∧ C = Plane.chords.trace (P.flatMap Block.rods) := by
  constructor
  · rintro ⟨c,sub,cost⟩
    obtain ⟨eq,opt⟩ := sharp_image_data two c sub cost
    exact (every_connected two eq).mp ⟨c,sub,opt⟩
  · intro img
    exact ((compact_sharp_iff two).mpr img).2

/-- A formulation using the minimum of ordinary spanning-tree costs,
without an implicit change from the user-supplied value of the MST. -/
theorem sharp_hausdorff_images (two : 2 ≤ s.card)
    {M : ℝ} (hm : IsLeast {w | MST.TreeCost dist s w} M) :
    (IsConnected C ∧ ↑s ⊆ C ∧
      μH[1] C = ENNReal.ofReal (((7+Real.sqrt 2)/10) * M)) ↔
    ∃ A P, Layout s A P ∧ C = Plane.chords.trace (P.flatMap Block.rods) := by
  rw [hm.unique (terminal_minimum s)]
  exact connected_sharp_iff two

end Oct

#print axioms Oct.every_connected
#print axioms Oct.compact_at_equality
#print axioms Oct.finitely_many_connected
#print axioms Oct.image_criterion
#print axioms Oct.connected_sharp_iff
#print axioms Oct.sharp_hausdorff_images
