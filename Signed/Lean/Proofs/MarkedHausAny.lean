import MarkedHausCover

/-! Enlarging the cells by a summable sequence of radii gives
the same network bound for arbitrary countable covers. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Marked.Haus
open MeasureTheory Metric Finset
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] {U : ℕ → Set X} {C : Set X}
    {s : Finset X} {δ : ℝ≥0∞}

theorem cover_bound (h : IsConnected C) (sub : ↑s ⊆ C)
    (hp : 0 < δ) (c : C ⊆ ⋃ i, U i) (d : ∀ i, ediam (U i) ≤ δ) :
    ENNReal.ofReal (steiner dist s) ≤
      (∑' i, ediam (U i)) + (2+(s.card:ℝ≥0∞)*3)*δ := by
  obtain ⟨e,he,sum⟩ := ENNReal.exists_pos_sum_of_countable hp.ne' ℕ
  let V := fun i => thickening (e i : ℝ) (U i)
  have cov : C ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (c hx)
    exact Set.mem_iUnion.mpr ⟨i,mem_thickening_iff.mpr
      ⟨x,hi,by rw [dist_self];exact he i⟩⟩
  have bound : ∀ i, ediam (V i) ≤ ediam (U i) + 2*(e i : ℝ≥0∞) :=
    fun i => ediam_thickening_le _
  have small : ∀ i, ediam (V i) ≤ 3 * δ := by
    intro i
    have k : (e i : ℝ≥0∞) ≤ δ := (le_tsum (f:=fun j => (e j : ℝ≥0∞)) i).trans sum.le
    refine (bound i).trans ?_
    calc
      _ ≤ δ + 2*δ := add_le_add (d i) (mul_le_mul_of_nonneg_left k bot_le)
      _ = 3*δ := by ring
  have total : (∑' i, ediam (V i)) ≤ (∑' i, ediam (U i)) + 2*δ := by
    apply (tsum_le_tsum (f:=fun i => ediam (V i)) (g:=fun i => ediam (U i) + 2*(e i : ℝ≥0∞)) bound).trans
    rw [tsum_add,ENNReal.tsum_mul_left]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left sum.le bot_le)
  refine (open_bound h (fun _ => isOpen_thickening) cov small sub).trans
    ((add_le_add total le_rfl).trans ?_)
  rw [nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem diameter_sum (U : ℕ → Set X) :
    (∑' i, ediam (U i)) = ∑' i, ⨆ _ : (U i).Nonempty, ediam (U i) ^ (1:ℝ) := by
  congr 1
  funext i
  rw [ENNReal.rpow_one]
  by_cases e : (U i).Nonempty
  · exact le_antisymm (le_iSup_of_le e le_rfl) (iSup_le fun _ => le_rfl)
  simp [Set.not_nonempty_iff_eq_empty.mp e]

end Oct.Marked.Haus
