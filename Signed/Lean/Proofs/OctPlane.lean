import OctLatticeNorm
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Group.Constructions

/-! A metric space for the regular octagonal plane, distinct from
the default product metric. -/
set_option autoImplicit false
noncomputable section
namespace Oct

@[ext] structure Plane where
  pt : ℝ × ℝ

namespace Plane
open Oct.Lattice

def octDist (a b : Plane) : ℝ := N (a.pt - b.pt)

instance : MetricSpace Plane where
  dist := octDist
  dist_self x := by simp [octDist]
  dist_comm x y := N_sub_comm x.pt y.pt
  dist_triangle x y z := by
    simpa [octDist] using N_add_le (x.pt - y.pt) (y.pt - z.pt)
  eq_of_dist_eq_zero := by
    intro x y h
    exact Plane.ext (sub_eq_zero.mp ((N_eq_zero_iff _).mp h))

theorem dist_def (a b : Plane) : dist a b = N (a.pt - b.pt) := rfl

theorem scaled (s : ℝ) (a b : Plane) :
    dist (Plane.mk (s • a.pt)) (Plane.mk (s • b.pt)) = |s| * dist a b := by
  simp only [dist_def, ← smul_sub, N_smul]

theorem translated (v : ℝ × ℝ) (a b : Plane) :
    dist (Plane.mk (v + a.pt)) (Plane.mk (v + b.pt)) = dist a b := by
  simp [dist_def]

end Plane
end Oct
