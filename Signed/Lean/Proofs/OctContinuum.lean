import OctEquality
import OctHausMinimum
import OctLatticeGrow

/-! Incidence and continuum forms of the sharp inequality. The
characterization concerns the terminal set in the two minima. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Oct
open Marked MST Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Finset MeasureTheory
open scoped Classical ENNReal

theorem incident {s : Finset Plane} (two : 2 ≤ s.card) :
    steiner dist s / terminalPrice s = (7+Real.sqrt 2)/10 ↔ ∃ P, Incidence s P :=
  (equality two).trans incidence_iff

theorem steiner_nn (s : Finset Plane) : 0 ≤ steiner dist s := by
  obtain ⟨_,_,t,_⟩ := plane_attains s
  obtain ⟨L,_,k⟩ := tree_network t
  exact (Haus.trip.nonneg L).trans_eq k

theorem continuum_bound {s : Finset Plane} {C : Set Plane}
    (h : IsConnected C) (sub : ↑s ⊆ C) :
    ENNReal.ofReal (((7+Real.sqrt 2)/10) * terminalPrice s) ≤ μH[1] C :=
  (ENNReal.ofReal_le_ofReal (greatest.1 s)).trans (Haus.lower h sub)

theorem continuum_equality {s : Finset Plane} (two : 2 ≤ s.card)
    {M : ℝ} (f : IsLeast {w | TreeCost dist s w} M) {S : ℝ≥0∞}
    (g : IsLeast {w : ℝ≥0∞ | ∃ C : Set Plane, IsCompact C ∧ IsConnected C ∧
      ↑s ⊆ C ∧ μH[1] C = w} S) :
    S.toReal / M = (7+Real.sqrt 2)/10 ↔ ∃ P, Incidence s P := by
  rw [f.unique (terminal_minimum s),g.unique (compact_minimum s),
    ENNReal.toReal_ofReal (steiner_nn s)]
  exact incident two

theorem continuum_sharp :
    IsLeast {z : ℝ | ∃ (s : Finset Plane) (C : Set Plane), 2 ≤ s.card ∧
      IsCompact C ∧ IsConnected C ∧ ↑s ⊆ C ∧ μH[1] C ≠ ∞ ∧
      (μH[1] C).toReal / terminalPrice s = z} ((7+Real.sqrt 2)/10) := by
  constructor
  · obtain ⟨s,two,k⟩ := sharp.1
    obtain ⟨C,cp,c,sub,h⟩ := compact_attains s
    refine ⟨s,C,two,cp,c,sub,?_,?_⟩
    · rw [h];exact ENNReal.ofReal_ne_top
    rw [h, ENNReal.toReal_ofReal (steiner_nn s)]
    exact k
  rintro _ ⟨s,C,two,_,c,sub,fin,rfl⟩
  rw [le_div_iff₀ ((terminal_positive s).mpr two)]
  have k := ENNReal.toReal_mono fin (Haus.lower c sub)
  rw [ENNReal.toReal_ofReal (steiner_nn s)] at k
  exact (greatest.1 s).trans k

end Oct
