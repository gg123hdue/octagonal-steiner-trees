import OctDartsFar
import OctDartsHalves

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One.Darts
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

open Oct.Fill.Loop Metric

variable {w : Pose2} {g i j : ℕ} {D K : ℝ}

def byProbe (g i : ℕ) (K : ℝ) :=
  ∀ (w : Pose2) (D : ℝ), 0 < D → probes w g i D →
    ∃ j ∈ tips, separationAt w g i j ≤ K*D

def byTrace (g i : ℕ) (K : ℝ) :=
  ∀ (w : Pose2) (D : ℝ), 0 < D → extent w g i ≤ D →
    ∃ j ∈ tips, separationAt w g i j ≤ K*D

theorem trace_of_probe (h : byProbe g i K) : byTrace g i K :=
  fun w D p up => h w D p (relax (full_tests w g i) up)

theorem probe_valid (r : rangeOK g i) : byProbe g i (rate g i) :=
  fun _ _ p h => (test_bound r p h).1

theorem price_base (hi : i < 3) (h : byTrace g i K) : 1 ≤ K := by
  by_contra! low
  let t : ℝ := 13/(1-K)
  let v : V := (t,0)
  have p : 0 < 1-K := by linarith
  have l : t ≤ N v := (le_abs_self v.1).trans (fst_le_N v)
  have e := (div_le_iff₀ p).mp l
  obtain ⟨up,down⟩ := shift_cost g hi v
  obtain ⟨j,hj,vj⟩ := h _ _ (by linarith [N_nonneg v]) up
  linarith only [low,e,vj,down _ hj]

theorem model_extent (sp : specialCell g i) (hg : g < 8) :
    extent (sample2 g i) g i ≤ val (value g i).d := by
  rw [extent,build_sample,build_sample]
  exact hausdorffDist_le_of_mem_dist (positive g i).le
    (fun _ h => reach sp hg false h) (fun _ h => reach sp hg true h)

theorem mul_rate (g i : ℕ) : rate g i * val (value g i).d = val (value g i).m :=
  div_mul_cancel₀ _ (positive _ _).ne'

theorem price_sharp (sp : specialCell g i) (hg : g < 8) (h : byTrace g i K) :
    rate g i ≤ K := by
  obtain ⟨j,hj,le⟩ := h _ _ (positive g i) (model_extent sp hg)
  exact (div_le_iff₀ (positive g i)).mpr ((prices sp j hj).trans le)

theorem sharp_rates (hg : g < 8) (hi : i < 3) :
    IsLeast {K | byTrace g i K} (rate g i) ∧
    IsLeast {K | byProbe g i K} (rate g i) := by
  have low {K : ℝ} (h : byTrace g i K) : rate g i ≤ K := by
    by_cases sp : specialCell g i
    · exact price_sharp sp hg h
    rw [unit_case sp]
    exact price_base hi h
  have ok := probe_valid (g:=g) (i:=i) (.inl ⟨hg,hi⟩)
  exact ⟨⟨trace_of_probe ok,fun _ u => low u⟩,⟨ok,fun _ u => low (trace_of_probe u)⟩⟩

theorem minimum_probe (r : rangeOK g i) (sp : specialCell g i)
    (nn : 0 ≤ D) (up : probes (sample2 g i) g i D) :
    val (value g i).d ≤ D := by
  by_contra! bad
  obtain ⟨z,l,h⟩ := exists_between bad
  obtain ⟨j,hj,q⟩ := probe_valid r _ _ (nn.trans_lt l) (relax up l.le)
  have less := mul_lt_mul_of_pos_left h (zero_lt_one.trans (greater sp))
  rw [mul_rate] at less
  exact (prices sp _ hj).not_gt (q.trans_lt less)

theorem attained (hg : g < 8) (hi : i < 3) (sp : specialCell g i) :
    extent (sample2 g i) g i = val (value g i).d ∧
    (∃ j ∈ tips, separationAt (sample2 g i) g i j = val (value g i).m) ∧
    (∀ j ∈ tips, val (value g i).m ≤ separationAt (sample2 g i) g i j) := by
  have r : rangeOK g i := .inl ⟨hg,hi⟩
  have up := model_extent sp hg
  have l := minimum_probe r sp hausdorffDist_nonneg (full_tests (sample2 g i) g i)
  obtain ⟨j,hj,h⟩ := trace_of_probe (probe_valid r) _ _ (positive g i) up
  rw [mul_rate] at h
  exact ⟨up.antisymm l,⟨j,hj,h.antisymm (prices sp _ hj)⟩,prices sp⟩

end Oct.One.Darts
#print axioms Oct.One.Darts.sharp_rates
#print axioms Oct.One.Darts.attained
