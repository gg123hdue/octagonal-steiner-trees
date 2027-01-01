import OctLatticeMinimum
import OctLatticeSixSites
import OctConstant

/-!
The sharp bound and six points with both costs phrased solely as minima over finite trees.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Motion.PlaneLift
open scoped Classical

/-- Both costs are minima of ordinary finite trees. Every extra vertex is free. -/
theorem finite_trees (s : Finset Plane) :
    ∃ M S : ℝ, IsLeast {w | MST.TreeCost dist s w} M ∧
      IsLeast {w | ∃ u : Finset Plane, s ⊆ u ∧ MST.TreeCost dist u w} S ∧
      ((7+Real.sqrt 2)/10)*M ≤ S := by
  obtain ⟨M,minimum,h⟩ := Oct.plane s
  exact ⟨M,steiner dist s,minimum,plane_minimum s,h⟩

/-- The paper's ratio in a formulation with no network or infimum in the statement. -/
theorem finite_sharp :
    IsLeast {z : ℝ | ∃ s : Finset Plane, 2 ≤ s.card ∧
      ∃ M S : ℝ, IsLeast {w | MST.TreeCost dist s w} M ∧
        IsLeast {w | ∃ u : Finset Plane, s ⊆ u ∧ MST.TreeCost dist u w} S ∧
        S/M = z} ((7+Real.sqrt 2)/10) := by
  obtain ⟨⟨s,hs,h⟩,low⟩ := Oct.sharp
  constructor
  · exact ⟨s,hs,_,_,terminal_minimum s,plane_minimum s,h⟩
  rintro z ⟨t,ht,M,S,c,d,rfl⟩
  rw [c.unique (terminal_minimum t),d.unique (plane_minimum t)]
  exact low ⟨t,ht,rfl⟩

/-- The exact terminal set and the two finite-tree minima at equality. -/
theorem finite_six :
    Model.six.card = 6 ∧ IsLeast {w | MST.TreeCost dist Model.six w} 5 ∧
      IsLeast {w | ∃ u : Finset Plane, Model.six ⊆ u ∧ MST.TreeCost dist u w}
        ((7+Real.sqrt 2)/2) := by
  rw [Model.check_terminals]
  obtain ⟨card,c,d⟩ := Oct.six
  rw [← c,← d]
  exact ⟨card,terminal_minimum _,plane_minimum _⟩

end
end Oct.Lattice
