import OctLatticeBox

/-!
The ordinary finite tree minimum in the noncompact octagonal plane.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

/-- The ordinary finite-tree interpretation, allowing arbitrary extra sites. -/
def treeValues (s : Finset Plane) : Set ℝ :=
  {w | ∃ u : Finset Plane, s ⊆ u ∧ MST.TreeCost dist u w}

theorem steiner_tree_le (s : Finset Plane) {w : ℝ} (h : w ∈ treeValues s) :
    steiner dist s ≤ w := by
  obtain ⟨u,sub,tree⟩ := h
  obtain ⟨L,k,rfl⟩ := tree_network tree
  exact steiner_le travel (fun x hx y hy => k x (sub hx) y (sub hy))

theorem plane_attains (s : Finset Plane) :
    ∃ u : Finset Plane, s ⊆ u ∧ MST.TreeCost dist u (steiner dist s) ∧
      (u \ s).card ≤ s.card-2 := by
  obtain ⟨R,h,fixed⟩ := Box.contains s
  obtain ⟨U,sub,tree,extra⟩ := steiner_tree Box.trip Box.cont (s.image (Box.project h))
  have t := tree_image (e:=dist) tree Box.pt Box.injective.injOn (fun _ _ _ _ => rfl)
  have covered : s ⊆ U.image Box.pt := by
    intro x hx
    exact mem_image.mpr ⟨_,sub (mem_image_of_mem _ hx),fixed x hx⟩
  have eq := le_antisymm (Box.lower s h) (steiner_tree_le s ⟨_,covered,t⟩)
  rw [eq] at t
  refine ⟨_,covered,t,?_⟩
  rw [card_sdiff_of_subset sub] at extra
  rw [card_sdiff_of_subset covered,card_image_of_injective _ Box.injective]
  have a : (s.image (Box.project h)).card ≤ s.card := card_image_le
  omega

theorem plane_minimum (s : Finset Plane) :
    IsLeast (treeValues s) (steiner dist s) := by
  obtain ⟨u,sub,t,_⟩ := plane_attains s
  exact ⟨⟨u,sub,t⟩,fun _ => steiner_tree_le s⟩

end
end Oct.Lattice
