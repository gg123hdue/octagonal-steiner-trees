import OctDartsTable
import OctDartsPose

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One.Darts
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

open Oct.Fill.Loop

variable {w : Pose2} {g i j : ℕ} {D : ℝ}

theorem test_bound (r : rangeOK g i) (pos : 0 < D) (h : probes w g i D) :
    (∃ j ∈ tips, separationAt w g i j ≤ rate g i * D) ∧
    ((∀ j ∈ tips, rate g i * D ≤ separationAt w g i j) →
      specialCell g i → fixedShape (value g i) (assign w D)) := by
  have sz : (assign w D).pos := by
    unfold Config.pos assign
    exact ⟨div_nonneg w.p.le (by norm_num),div_nonneg w.q.le (by norm_num),by dsimp;positivity⟩
  have eq := finite_table r sz (into_tests h)
  simp only [large,gap_assigned,show 5*(assign w D).d = D by unfold assign;dsimp;ring] at eq
  exact eq

theorem rate_nn (g i : ℕ) : 0 ≤ rate g i := by
  by_cases h : specialCell g i
  · exact zero_le_one.trans (greater h).le
  rw [unit_case h];norm_num

theorem relax {D' : ℝ} (h : probes w g i D) (up : D ≤ D') : probes w g i D' := by
  intro s j hj
  obtain ⟨z,m,p⟩ := h s j hj
  exact ⟨z,m,p.trans up⟩

theorem global_bound (hg : g < 8) (hi : i < 3) (w : Pose2)
    (pos : 0 < extent w g i) :
    (∃ j ∈ tips, separationAt w g i j ≤ rate g i * extent w g i) ∧
    ((∀ j ∈ tips, rate g i * extent w g i ≤ separationAt w g i j) →
      specialCell g i → fixedShape (value g i) (assign w (extent w g i))) :=
  test_bound (.inl ⟨hg,hi⟩) pos (full_tests w g i)

theorem prices (sp : specialCell g i) :
    ∀ j ∈ tips, val (value g i).m ≤ separationAt (sample2 g i) g i j := by
  have check : tips.all (fun j => above (prod (sint 16) (value g i).m)
      (digit g i true j - digit g i false i)) = true := by
    rcases sp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  intro j hj
  have h := above_sound (List.all_eq_true.mp check j hj)
  rw [val_prod,val_int] at h
  norm_num at h
  rw [separationAt,dist_comm,build_sample,build_sample,realizes,realizes,gap16]
  linarith only [h]

end Oct.One.Darts
#print axioms Oct.One.Darts.global_bound
#print axioms Oct.One.Darts.prices
