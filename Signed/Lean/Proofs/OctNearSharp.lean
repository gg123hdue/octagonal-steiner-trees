import OctNearAll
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


/-- Recovery for any two sharp terminal sets and any two connected
minimizing sets. Neither drawing nor a correspondence is specified. -/
theorem sharp_images {n : ℕ} (hn : 1 ≤ n)
    {X Y : Set Plane} (lo : 2 ≤ s.card) (lo' : 2 ≤ t.card)
    (hi : s.card ≤ 5*n+1) (hi' : t.card ≤ 5*n+1)
    (xs : Exact s) (xt : Exact t) (cs : ConnectedOpt s X) (ct : ConnectedOpt t Y) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      2^40*(n : ℝ)*Metric.hausdorffDist X Y := by
  obtain ⟨_,_,p,rfl⟩ := (every_connected lo xs).mp cs
  obtain ⟨_,_,q,rfl⟩ := (every_connected lo' xt).mp ct
  have hp := p.incidence.rank
  have hq := q.incidence.rank
  exact all_scales hn p q (by omega) (by omega)

end Oct.NearBlocks
#print axioms Oct.NearBlocks.sharp_images
