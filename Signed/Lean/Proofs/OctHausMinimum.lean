import OctHausSegment
import MarkedHausLower
import OctLatticeMinimum

/-! The metric Steiner infimum, the attained minimum over finite
trees, and the minimum Hausdorff length over connected sets agree.
The minimum can be attained by a compact connected set. -/

set_option autoImplicit false
noncomputable section
namespace Oct
open Marked MeasureTheory
open scoped ENNReal Classical

theorem compact_attains (s : Finset Plane) :
    ∃ C : Set Plane, IsCompact C ∧ IsConnected C ∧ ↑s ⊆ C ∧
      μH[1] C = ENNReal.ofReal (steiner dist s) := by
  obtain ⟨u,sub,t,_⟩ := Lattice.plane_attains s
  obtain ⟨K,k,b⟩ := tree_network t
  have net : Network s K := fun _ x _ y => k _ (sub x) _ (sub y)
  obtain ⟨C,cp,conn,hs,e⟩ := Plane.chords.continuum net
  refine ⟨C,cp,conn,hs,le_antisymm ?_ (Haus.lower conn hs)⟩
  rwa [b] at e

theorem compact_minimum (s : Finset Plane) :
    IsLeast {w : ℝ≥0∞ | ∃ C : Set Plane, IsCompact C ∧ IsConnected C ∧
      ↑s ⊆ C ∧ μH[1] C = w} (ENNReal.ofReal (steiner dist s)) := by
  refine ⟨compact_attains s,?_⟩
  rintro _ ⟨_,_,conn,hs,rfl⟩
  exact Haus.lower conn hs

theorem connected_minimum (s : Finset Plane) :
    IsLeast {w : ℝ≥0∞ | ∃ C : Set Plane, IsConnected C ∧
      ↑s ⊆ C ∧ μH[1] C = w} (ENNReal.ofReal (steiner dist s)) := by
  obtain ⟨C,_,conn,sub,e⟩ := compact_attains s
  refine ⟨⟨C,conn,sub,e⟩,?_⟩
  rintro _ ⟨_,m,g,rfl⟩
  exact Haus.lower m g

end Oct
