import OctFixedInfimum

/-! Reader-facing statements using minima over the conventional
finite trees on the terminals and on arbitrary finite supersets. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Oct
open Marked MST Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Finset MeasureTheory
open scoped Classical ENNReal

def treeRatiosAt (n : ℕ) : Set ℝ :=
  {z | ∃ (s : Finset Plane) (M S : ℝ), 2 ≤ s.card ∧ s.card = n ∧
    IsLeast {w | TreeCost dist s w} M ∧
    IsLeast {w | ∃ u : Finset Plane, s ⊆ u ∧ TreeCost dist u w} S ∧ S/M = z}

theorem treeRatiosAt_eq (n : ℕ) : treeRatiosAt n = ratiosAt n := by
  ext z
  constructor
  · rintro ⟨s,M,S,two,c,f,g,rfl⟩
    exact ⟨s,two,c,by rw [f.unique (terminal_minimum s),g.unique (plane_minimum s)]⟩
  rintro ⟨s,two,c,rfl⟩
  exact ⟨s,_,_,two,c,terminal_minimum s,plane_minimum s,rfl⟩

theorem fixed_tree_infimum {n : ℕ} (big : 6 ≤ n) :
    IsGLB (treeRatiosAt n) ((7+Real.sqrt 2)/10) := by
  rw [treeRatiosAt_eq]
  exact fixed_infimum big

theorem fixed_tree_minimum {n : ℕ} (big : 6 ≤ n) :
    (∃ z, IsLeast (treeRatiosAt n) z) ↔ ∃ k : ℕ, 0 < k ∧ n = 5*k+1 := by
  rw [treeRatiosAt_eq,← fixed_attainment]
  constructor
  · rintro ⟨z,g⟩
    have eq := g.isGLB.unique (fixed_infimum big)
    exact eq ▸ g.1
  exact fun h => ⟨_,h,(fixed_infimum big).1⟩

theorem finite_incidence {s : Finset Plane} (two : 2 ≤ s.card)
    {M S : ℝ} (f : IsLeast {w | TreeCost dist s w} M)
    (g : IsLeast {w | ∃ u : Finset Plane, s ⊆ u ∧ TreeCost dist u w} S) :
    S/M = (7+Real.sqrt 2)/10 ↔ ∃ P : List Block,
      (∀ x, x ∈ s ↔ ∃ b ∈ P, x ∈ b.sites) ∧
      s.card + P.length = 6 * P.length + 1 ∧
      ∀ x ∈ s, ∀ y ∈ s, Assembly.Route P (dist x y) x y := by
  rw [f.unique (terminal_minimum s),g.unique (plane_minimum s),incident two]
  constructor
  · rintro ⟨P,h⟩
    exact ⟨P,h.cover,h.rank,h.paths⟩
  rintro ⟨P,c,r,d⟩
  exact ⟨P,c,r,d⟩

end Oct
