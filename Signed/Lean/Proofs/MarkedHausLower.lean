import MarkedHausAny

/-! The finite metric Steiner price is bounded by the length of
every connected set containing the prescribed terminals. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Marked.Haus
open MeasureTheory Metric Finset
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem lower {C : Set X} {s : Finset X}
    (h : IsConnected C) (sub : ↑s ⊆ C) :
    ENNReal.ofReal (steiner dist s) ≤ μH[1] C := by
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro ε pos _
  let k : ℝ≥0∞ := 2 + (s.card:ℝ≥0∞)*3
  have nz : k ≠ 0 := by unfold k; positivity
  have nt : k ≠ ∞ := by unfold k; finiteness
  let δ := (ε:ℝ≥0∞) / k
  have hp : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr pos).ne' nt
  have eq : k * δ = (ε:ℝ≥0∞) := ENNReal.mul_div_cancel nz nt
  rw [Measure.hausdorffMeasure_apply]
  apply le_trans _ (add_le_add (le_iSup₂ δ hp) le_rfl)
  rw [ENNReal.iInf_add]
  refine le_iInf fun U => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun c => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun d => ?_
  rw [← eq,← diameter_sum]
  exact cover_bound h sub hp c d

end Oct.Marked.Haus
