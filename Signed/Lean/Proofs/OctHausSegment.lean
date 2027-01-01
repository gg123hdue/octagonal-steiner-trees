import OctPlane
import MarkedHausTrace

/-! A linearly parametrized segment has Hausdorff measure bounded
by the octagonal chord length. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Plane
open Oct.Lattice Marked Marked.Haus MeasureTheory
open scoped ENNReal NNReal

instance : MeasurableSpace Plane := borel Plane
instance : BorelSpace Plane := ⟨rfl⟩
instance : Nonempty Plane := ⟨⟨0⟩⟩

def segmentMap (x y : Plane) (u : ℝ) : Plane :=
  ⟨x.pt + u • (y.pt-x.pt)⟩

theorem segment_length (x y : Plane) (u v : ℝ) :
    dist (segmentMap x y u) (segmentMap x y v) = dist x y * dist u v := by
  simp only [segmentMap,dist_def,add_sub_add_left_eq_sub,← sub_smul,N_smul,Real.dist_eq]
  rw [N_sub_comm y.pt x.pt,mul_comm]

theorem segment_lip (x y : Plane) :
    LipschitzWith (nnDist x y) (segmentMap x y) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro u v
  rw [segment_length,coe_nnDist]

def chords : Segments Plane where
  join x y := segmentMap x y '' Set.Icc 0 1
  left x y := ⟨0,⟨le_rfl,zero_le_one⟩,by ext <;> simp [segmentMap]⟩
  right x y := ⟨1,⟨zero_le_one,le_rfl⟩,by ext <;> simp [segmentMap]⟩
  compact x y := isCompact_Icc.image (segment_lip x y).continuous
  connected x y := isPreconnected_Icc.image _ (segment_lip x y).continuous.continuousOn
  bill x y := by
    apply ((segment_lip x y).hausdorffMeasure_image_le (d:=1) zero_le_one _).trans
    rw [hausdorffMeasure_real,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,
      ENNReal.rpow_one,mul_one,← eDist_nnDist,edist_dist]

end Oct.Plane
