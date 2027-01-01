import OctDartsSharp
import OctDartsOmitted

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One.Darts
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

variable {w : Pose2} {g i : ℕ} {D : ℝ}

theorem sharp_probes (rg : rangeOK g i) :
    IsLeast {K | byProbe g i K} (rate g i) := by
  rcases rg with ⟨a,b⟩|⟨rfl,rfl⟩
  · exact (sharp_rates a b).2
  refine ⟨probe_valid (.inr ⟨rfl,rfl⟩),?_⟩
  intro K h
  have corner : probes omitted 10 2 (val (value 10 2).d) := by
    rw [show val (value 10 2).d = 102 by norm_num [value,val]]
    exact corners_omitted
  obtain ⟨j,hj,t⟩ := (show byProbe 10 2 K from h) _ _ (positive _ _) corner
  exact (div_le_iff₀ (positive _ _)).mpr
    ((prices (g:=10) (i:=2) (by simp [specialCell]) j hj).trans t)

theorem table_samples (sp : specialCell g i) :
    probes (sample2 g i) g i (val (value g i).d) := by
  by_cases hg : g < 8
  · exact relax (full_tests _ _ _) (model_extent sp hg)
  obtain ⟨rfl,rfl⟩ : g=10 ∧ i=2 := by unfold specialCell at sp;omega
  rw [show val (value 10 2).d = 102 by norm_num [value,val]]
  exact corners_omitted

theorem range_special (sp : specialCell g i) : rangeOK g i := by
  unfold rangeOK
  unfold specialCell at sp
  omega

theorem probe_attained (sp : specialCell g i) :
    IsLeast {D | 0 ≤ D ∧ probes (sample2 g i) g i D} (val (value g i).d) ∧
    (∃ j ∈ tips, separationAt (sample2 g i) g i j = val (value g i).m) ∧
    ∀ j ∈ tips, val (value g i).m ≤ separationAt (sample2 g i) g i j := by
  have r := range_special sp
  have up := table_samples sp
  obtain ⟨j,hj,v⟩ := probe_valid r _ _ (positive g i) up
  rw [mul_rate] at v
  exact ⟨⟨⟨(positive _ _).le,up⟩,fun _ h => minimum_probe r sp h.1 h.2⟩,
    ⟨j,hj,v.antisymm (prices sp _ hj)⟩,prices sp⟩

/-- At a price above one, normalize all distances by the same positive
number. The four real parameters are then forced. -/
theorem unique_at (sp : specialCell g i) (pos : 0 < D)
    (m : probes w g i D)
    (high : ∀ j ∈ tips, rate g i * D ≤ separationAt w g i j) :
    let t := D / val (value g i).d
    0 < t ∧ w.a=t*(sample2 g i).a ∧ w.b=t*(sample2 g i).b ∧
    w.shift=t • (sample2 g i).shift := by
  have h := (test_bound (range_special sp) pos m).2 high sp
  have p := positive g i
  simp only [fixedShape,assign] at h
  obtain ⟨a,b,x,y⟩ := h
  dsimp only [sample2,readV]
  refine ⟨div_pos pos p,?_,?_,?_⟩
  · field_simp;linarith only [a]
  · field_simp;linarith only [b]
  ext
  · simp only [Prod.smul_fst,smul_eq_mul];field_simp;linarith only [x]
  · simp only [Prod.smul_snd,smul_eq_mul];field_simp;linarith only [y]

end Oct.One.Darts
#print axioms Oct.One.Darts.sharp_probes
#print axioms Oct.One.Darts.probe_attained
#print axioms Oct.One.Darts.unique_at
