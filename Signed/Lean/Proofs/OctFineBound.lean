import OctFixedRates
import OctFinePadded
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


theorem vanish_padding {A B K : ℝ} (nn : 0 ≤ K)
    (h : ∀ d : ℝ, 0<d → A-2*d ≤ K*(B+2*d)) : A ≤ K*B := by
  by_contra! bad
  let d := (A-K*B)/(4*(1+K))
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  have e : 4*(1+K)*d=A-K*B := mul_div_cancel₀ _ (by linarith)
  linarith only [h d hd,e,bad]

theorem fill_budget {a b c z : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : ∀ L : ℝ, 0<L → L*b<c → L*a≤z) : c/b*a ≤ z := by
  by_contra! bad
  obtain ⟨L,lo,hi⟩ := exists_between (max_lt (div_pos hc hb) ((div_lt_iff₀ ha).mpr bad))
  obtain ⟨pos,low⟩ := max_lt_iff.mp lo
  exact (not_lt_of_ge (h L pos ((lt_div_iff₀ hb).mp hi))) ((div_lt_iff₀ ha).mp low)

/-- This is an inequality for every valid constant, not only for a supremum
of ratios for drawings with different cardinalities. -/
theorem fine_bound (hk : 1≤k) (h : FixedGlobal k M) :
    7*(3*r-2)/((27+12*r)*(10+u)) * (k:ℝ) - 9/(10+u) ≤ M := by
  have hu : 0 < u := by unfold u;linarith [r_lo]
  have hm := le_trans (one_cap _) (fixed_min hk h)
  have nn : 0 ≤ M := by linarith only [hm]
  have h1 : 0 < (3*r-2)/4 := by linarith [r_lo]
  have h2 : 0 < (27+12*r)/14 := by linarith [r_lo]
  have h3 : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have key : (k:ℝ) / ((27+12*r)/14)*((3*r-2)/4) ≤ M*(5+u/2)+9/2 := by
    apply fill_budget h1 h2 h3
    intro L hl cap
    rw [← sub_le_iff_le_add]
    apply vanish_padding nn
    intro d hd
    obtain ⟨s,t,A,B,P,Q,p,q,sz,tz,near,far⟩ := GridProof.Fine.exact_budget hk hl cap hd
    exact far.trans ((h (fixed_layout p sz) (fixed_layout q tz)).trans
      (mul_le_mul_of_nonneg_left near nn))
  have h4 : 0 < 27+12*r := by linarith [r_lo]
  have h5 : 0 < 10+u := by linarith
  rw [show 7*(3*r-2)/((27+12*r)*(10+u)) * (k:ℝ) - 9/(10+u) =
    ((k:ℝ)/((27+12*r)/14)*((3*r-2)/4)-9/2)/(5+u/2) by
      rw [show 5+u/2=(10+u)/2 by ring]
      field_simp
      ring]
  exact (div_le_iff₀ (by linarith : 0 < 5+u/2)).mpr (by linarith only [key])

end Oct.LocalBound
#print axioms Oct.LocalBound.fine_bound
