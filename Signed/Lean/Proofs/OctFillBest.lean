import OctFineRecovery
import OctFillPair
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


theorem same_small {k : ℕ} (hk : 1 ≤ k) (small : k ≤ 3) : SameSizeBest k = Best k := by
  refine le_antisymm (narrow_rate hk).2.1 ((best_exists hk).2 ?_)
  have v : FixedGlobal k (SameSizeBest k) := (fixed_global_least hk).1
  have h := le_trans (one_cap _) (fixed_min hk v)
  have f : Fill.Fixed k (SameSizeBest k) :=
    fun p q a b => v (fixed_layout p a) (fixed_layout q b)
  intro s t X Y p q
  apply lift_bound p q h
  rintro A B P Q a b ha hb rfl rfl
  exact (Fill.small_budget (zero_le_one.trans h) small).mp f a b ha hb

end Oct.LocalBound
#print axioms Oct.LocalBound.same_small
