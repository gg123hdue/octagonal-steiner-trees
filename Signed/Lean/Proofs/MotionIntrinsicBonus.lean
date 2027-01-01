import MotionSpokeLinear
import MotionTiltBonus

/-! The static intrinsic-distance reward works without any visibility,
combinatorial genericity or geodesic uniqueness hypothesis. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Filter
open Oct.Extremal (dev)
open scoped Topology
namespace Oct.Motion

variable {M J K : Type} [Fintype M] [Fintype J] [Fintype K]
    [DecidableEq M] [DecidableEq K]

theorem Layout.intrinsic_pair (z : Layout M J K) (T : Mesh (Labels M K))
    (n : ℕ) (i j : Labels M K) (h : Positive T.faces (dev z.p)) :
    z.FixedBonus T n (fun p => Tilt.base T p i j) := by
  obtain ⟨W,eq,near⟩ := Spoke.local_support h i j
  left
  intro v _
  refine ⟨W v,?_⟩
  filter_upwards [(linear_path z.p v).eventually near] with t ht
  rw [map_add,map_smul,smul_eq_mul,eq] at ht
  exact ht

theorem Layout.intrinsic_bonus (z : Layout M J K) (T : Mesh (Labels M K))
    (n : ℕ) (i j : Option M) (h : Positive T.faces (dev z.p)) :
    z.FixedBonus T n (fun p => Tilt.base T p (.inl i) (.inl j)) :=
  z.intrinsic_pair T n (.inl i) (.inl j) h

theorem Tilt.Reward.intrinsic_support (T : Mesh (Labels M K)) (n : ℕ) (z : Layout M J K)
    (i j : Labels M K) (h : Positive T.faces (dev z.p)) :
    z.FixedBonus T n ((intrinsic T i j).smooth n) :=
  z.intrinsic_pair T n i j h

end Oct.Motion
