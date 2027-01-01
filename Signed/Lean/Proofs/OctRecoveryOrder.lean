import OctAlignedGap
import OctGridLower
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

variable {n k : ℕ} {X Y : Set Plane}

def Factors (k : ℕ) : Set ℝ := {c | ∃ (s t : Finset Plane) (X Y : Set Plane),
  Eligible k s X ∧ Eligible k t Y ∧ 0 < Metric.hausdorffDist X Y ∧
  c = Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) / Metric.hausdorffDist X Y}

def Best (k : ℕ) := sSup (Factors k)

def AllValid (k : ℕ) (M : ℝ) := ∀ {s t : Finset Plane} {X Y : Set Plane},
  Eligible k s X → Eligible k t Y →
  Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ M * Metric.hausdorffDist X Y

theorem cap_member (k : ℕ) : cap (k/2) ∈ Factors k := by
  obtain ⟨s,t,X,Y,w,pos,eq⟩ := realizes k
  exact ⟨_,_,_,_,w.left,w.right,pos,(eq_div_iff pos.ne').mpr eq.symm⟩

theorem upper_of_valid (v : AllValid k M) : M ∈ upperBounds (Factors k) := by
  rintro x ⟨s,t,X,Y,p,q,pos,rfl⟩
  exact (div_le_iff₀ pos).mpr (v p q)

theorem valid_of_upper (hk : 1 ≤ k) (v : M ∈ upperBounds (Factors k)) : AllValid k M := by
  intro s t X Y p q
  rcases (show 0 ≤ Metric.hausdorffDist X Y from Metric.hausdorffDist_nonneg).eq_or_lt with e|pos
  · have lim := global_images hk p q
    rw [← e,mul_zero] at lim ⊢
    exact lim
  exact (div_le_iff₀ pos).mp (v (show _ ∈ Factors k from ⟨s,t,X,Y,p,q,pos,rfl⟩))

theorem global_valid (hk : 1 ≤ k) : AllValid k (2^16*(k:ℝ)) := by
  intro s t X Y p q
  exact global_images hk p q

theorem best_exists (hk : 1 ≤ k) : IsLeast {c : ℝ | AllValid k c} (Best k) := by
  have ne : (Factors k).Nonempty := ⟨_,cap_member k⟩
  have h : IsLUB (Factors k) (Best k) := isLUB_csSup ne ⟨_,upper_of_valid (global_valid hk)⟩
  exact ⟨valid_of_upper hk h.1,fun _ m => h.2 (upper_of_valid m)⟩

/-- Linear order of the least unrestricted recovery constant, for all budgets. -/
theorem linear_order (k : ℕ) (hk : 1 ≤ k) :
    (k:ℝ)/50000 < Best k ∧ Best k ≤ 2^16*(k:ℝ) := by
  have least := best_exists hk
  have valid : AllValid k (Best k) := least.1
  have lower : cap (k/2) ≤ Best k := upper_of_valid valid (cap_member k)
  have one := (one_cap _).trans lower
  refine ⟨?_,least.2 (global_valid hk)⟩
  by_cases small : k<8
  · have le : (k:ℝ)<8 := by exact_mod_cast small
    linarith only [one,le]
  by_cases mid : k ≤ 90000
  · have le : (k:ℝ) ≤ 90000 := by exact_mod_cast mid
    have l := (monotone_cap (show 4 ≤ k/2 by omega)).trans lower
    rw [show cap 4 = (27*r-25)/7 by rfl] at l
    linarith only [le,l,rL]
  obtain ⟨s,t,A,B,P,Q,p,q,sp,sq,_,up,d,_⟩ := GridProof.witnesses (k:=k) (by omega)
  have test := valid (eligible_of_layout p (by omega)) (eligible_of_layout q sq)
  have le : (90000:ℝ)<k := by exact_mod_cast (show 90000<k by omega)
  linarith only [d,test,le,mul_le_mul_of_nonneg_left up (le_trans zero_le_one one)]

end Oct.LocalBound
#print axioms Oct.LocalBound.best_exists
#print axioms Oct.LocalBound.linear_order
