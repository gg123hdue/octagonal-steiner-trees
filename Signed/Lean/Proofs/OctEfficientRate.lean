import OctEfficientAll
import OctFillBest
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Oct.LocalBound
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Model Oct.Firm
open scoped Classical
local notation "V" => ℝ × ℝ
variable {x y t D M : ℝ}

open Sector
variable {s t' : Finset Plane} {P Q : List Block}
  {a b c d a' b' : Block} {A B : Assembly.Matrix} {i j z : Plane}

open Oct.Proximity


open Metric
variable {n k : ℕ} {X Y : Set Plane}

theorem probe_valid (hk : 1 ≤ k) : AllValid k (min (424*(k:ℝ)) (1365/2+165/2*(k:ℝ))) := by
  intro s t X Y p q
  apply lift_bound p q
  · have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact le_min (by linarith) (by linarith)
  rintro A B P Q a b ha hb rfl rfl
  exact Oct.Narrow.Efficient.efficient a b ha hb


theorem probe_rate (hk : 1 ≤ k) :
    max ((k:ℝ)/44) ((k:ℝ)/30-17/20) < SameSizeBest k ∧
      SameSizeBest k ≤ Best k ∧ Best k ≤ min (424*(k:ℝ)) (1365/2+165/2*(k:ℝ)) :=
  ⟨(shifted_grid_rate hk).1,(shifted_grid_rate hk).2.1,
    (best_exists hk).2 (probe_valid hk)⟩

open Oct.Narrow.Efficient Oct.Narrow.Width

theorem cluster_rate {t : Finset Plane} (lo : 2 ≤ s.card) (lo' : 2 ≤ t.card)
    (xs : Exact s) (xt : Exact t) (cs : ConnectedOpt s X) (ct : ConnectedOpt t Y)
    (hs : BoundedSteps s (hausdorffDist X Y) M) (ht : BoundedSteps t (hausdorffDist X Y) M)
    (nn : 0 ≤ M) :
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      15*M+832*hausdorffDist X Y := by
  obtain ⟨_,_,p,rfl⟩ := (every_connected lo xs).mp cs
  obtain ⟨_,_,q,rfl⟩ := (every_connected lo' xt).mp ct
  exact from_components p q hs ht nn

end Oct.LocalBound
#print axioms Oct.LocalBound.probe_rate
#print axioms Oct.LocalBound.cluster_rate
