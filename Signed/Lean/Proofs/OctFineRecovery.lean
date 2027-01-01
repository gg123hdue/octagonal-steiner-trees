import OctFineBound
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


theorem grid_slope : 1/30 < 7*(3*r-2)/((27+12*r)*(10+u)) := by
  have r0 := r_lo
  have h : 468 < 331*r := by
    by_contra! b
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 468-331*r)
      (by linarith : 0 ≤ 468+331*r),r_sq]
  unfold u
  have h1 : 0 < (27+12*r)*(10+r/2) := mul_pos (by linarith) (by linarith)
  rw [lt_div_iff₀ h1]
  linarith only [h,r_sq]

theorem fine_strict (hk : 1≤k) (h : FixedGlobal k M) :
    (k:ℝ)/30-17/20 < M := by
  have hr := r_lo
  have small : 9/(10+u) < 17/20 := by
    unfold u
    rw [div_lt_iff₀ (by linarith : 0 < 10+r/2)]
    linarith
  have ht := mul_lt_mul_of_pos_right grid_slope (by exact_mod_cast (show 0<k by omega) : 0<(k:ℝ))
  linarith only [ht,small,fine_bound hk h]

theorem shifted_grid_rate (hk : 1 ≤ k) :
    max ((k:ℝ)/44) ((k:ℝ)/30-17/20) < SameSizeBest k ∧
      SameSizeBest k ≤ Best k ∧ Best k ≤ 4096*(k:ℝ) := by
  have valid : FixedGlobal k (SameSizeBest k) := (fixed_global_least hk).1
  have lower := fixed_min hk valid
  have fine := fine_strict hk valid
  refine ⟨max_lt ?_ fine,(narrow_rate hk).2⟩
  by_cases small : k<8
  · have le : (k:ℝ)<8 := by exact_mod_cast small
    linarith only [le,lower,one_cap (k/2)]
  by_cases mid : k ≤ 82
  · have le : (k:ℝ) ≤ 82 := by exact_mod_cast mid
    have l := (monotone_cap (show 4 ≤ k/2 by omega)).trans lower
    rw [show cap 4 = (27*r-25)/7 by rfl] at l
    linarith only [le,l,rL]
  have hi : (83:ℝ) ≤ k := by exact_mod_cast (show 83 ≤ k by omega)
  linarith only [hi,fine]

end Oct.LocalBound
#print axioms Oct.LocalBound.grid_slope
#print axioms Oct.LocalBound.fine_strict
#print axioms Oct.LocalBound.shifted_grid_rate
