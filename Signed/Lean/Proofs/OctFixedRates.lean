import OctNarrowRecovery
import OctFixedRecovery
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


variable {k : ℕ}

theorem narrow_valid (hk : 1 ≤ k) : AllValid k (4096*(k:ℝ)) := by
  intro s t X Y p q
  apply lift_bound p q
  · have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [h]
  rintro A B P Q a b ha hb rfl rfl
  exact Oct.Narrow.narrow_all hk a b ha hb

theorem narrow_rate (hk : 1 ≤ k) :
    (k:ℝ)/48500 < SameSizeBest k ∧ SameSizeBest k ≤ Best k ∧ Best k ≤ 4096*(k:ℝ) :=
  ⟨(fixed_linear hk).1,(fixed_linear hk).2.1,(best_exists hk).2 (narrow_valid hk)⟩

end Oct.LocalBound
#print axioms Oct.LocalBound.narrow_rate
