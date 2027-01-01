import OctNearLinear
import OctProximityWide
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Oct.NearBlocks
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
variable {s t l r' : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {D R : ℝ}

open Oct.Proximity
local notation "V" => ℝ × ℝ
variable {S k l m i : ℝ} {d f g : V} {w z' : Plane}

theorem match_all (p : Layout s A P) (q : Layout t B Q) : Both P Q := by
  intro D S hd ds pq qp survey back a x d f g k ma v big
  exact large_frame p q hd ds pq qp survey back ma v big

/-- Uniform recovery without a lower scale bound or a hypothesis that
the two unmarked images have corresponding combinatorics. -/
theorem all_scales {n : ℕ} (hn : 1 ≤ n) (p : Layout s A P) (q : Layout t B Q)
    (lp : P.length ≤ n) (lq : Q.length ≤ n) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      2^40*(n : ℝ)*Metric.hausdorffDist (ink P) (ink Q) :=
  linear hn p q lp lq (match_all p q) (match_all q p)

end Oct.NearBlocks

#print axioms Oct.NearBlocks.match_all
#print axioms Oct.NearBlocks.all_scales
