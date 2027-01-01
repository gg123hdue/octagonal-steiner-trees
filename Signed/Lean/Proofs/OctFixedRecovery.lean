import OctGridExact
import OctLocalChainExact
import OctRecoveryOrder
import OctOneSidedImages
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

/-- Each network uses a sharp set of exactly 5k+1 terminals. -/
structure Fixed (k : ℕ) (s : Finset Plane) (X : Set Plane) : Prop where
  card : s.card = 5*k+1
  sharp : Exact s
  opt : ConnectedOpt s X

theorem Fixed.eligible (p : Fixed k s X) (hk : 1 ≤ k) : Eligible k s X := by
  have eq := p.card
  exact .inr ⟨by omega,eq.le,p.sharp,p.opt⟩

theorem fixed_layout (p : Layout s A P) (e : P.length = k) : Fixed k s (ink P) :=
  ⟨by rw [p.size.2,e],p.equality,(every_connected (Images.two p) p.equality).mpr ⟨_,_,p,rfl⟩⟩

def FixedLocal (k : ℕ) (M : ℝ) :=
  ∀ {s t : Finset Plane} {X Y : Set Plane}, Fixed k s X → Fixed k t Y →
    Spaced s (hausdorffDist X Y) → Spaced t (hausdorffDist X Y) →
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ M*hausdorffDist X Y

theorem fixed_witness (hk : 1 ≤ k) :
    ∃ (s t : Finset Plane) (X Y : Set Plane), Fixed k s X ∧ Fixed k t Y ∧
      Spaced s (hausdorffDist X Y) ∧ Spaced t (hausdorffDist X Y) ∧
      hausdorffDist X Y=1/10000 ∧
      hausdorffDist (↑s : Set Plane) (↑t : Set Plane) = cap (k/2)*hausdorffDist X Y := by
  obtain ⟨s,t,A,B,P,Q,p,q,hp,hq,lp,lq,dist,marked⟩ := Example.exact_attaining k hk
  refine ⟨s,t,ink P,ink Q,fixed_layout p hp,fixed_layout q hq,?_,?_,?_,?_⟩
  · rw [dist];exact (intrinsic p.incidence).mp lp
  · rw [dist];exact (intrinsic q.incidence).mp lq
  · rw [dist];rfl
  rw [dist,marked]

theorem fixed_local_least (hk : 1 ≤ k) :
    IsLeast {M : ℝ | FixedLocal k M} (cap (k/2)) := by
  refine ⟨?_,?_⟩
  · intro s t X Y p q hp hq
    exact local_images (p.eligible hk) (q.eligible hk) hp hq
  intro M h
  obtain ⟨s,t,X,Y,p,q,hp,hq,d,e⟩ := fixed_witness hk
  exact le_of_mul_le_mul_right (e.ge.trans ((show FixedLocal k M from h) p q hp hq))
    (by rw [d];norm_num)

def FixedGlobal (k : ℕ) (M : ℝ) :=
  ∀ {s t : Finset Plane} {X Y : Set Plane}, Fixed k s X → Fixed k t Y →
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ M*hausdorffDist X Y

def SameSizeBest (k : ℕ) := sInf {M : ℝ | FixedGlobal k M}

theorem global_to_fixed (hk : 1 ≤ k) (h : AllValid k M) : FixedGlobal k M :=
  fun p q => h (p.eligible hk) (q.eligible hk)

theorem fixed_min (hk : 1 ≤ k) (h : FixedGlobal k M) : cap (k/2) ≤ M :=
  (fixed_local_least hk).2 (show FixedLocal k M from fun p q _ _ => h p q)

theorem fixed_global_least (hk : 1 ≤ k) :
    IsLeast {M : ℝ | FixedGlobal k M} (SameSizeBest k) := by
  let T := {M : ℝ | FixedGlobal k M}
  have living : T.Nonempty := ⟨_,global_to_fixed hk (global_valid hk)⟩
  have below : BddBelow T := ⟨cap (k/2),fun _ h => fixed_min hk h⟩
  refine ⟨?_,fun _ h => csInf_le below h⟩
  intro s t X Y p q
  rcases (show 0 ≤ hausdorffDist X Y from hausdorffDist_nonneg).eq_or_lt with zero|pos
  · have est := global_to_fixed hk (global_valid hk) p q
    rw [← zero,mul_zero] at est ⊢
    exact est
  apply (div_le_iff₀ pos).mp
  exact le_csInf living (fun _ h => (div_le_iff₀ pos).mpr ((show FixedGlobal k _ from h) p q))

theorem fixed_linear (hk : 1 ≤ k) :
    (k:ℝ)/48500 < SameSizeBest k ∧ SameSizeBest k ≤ Best k ∧ Best k ≤ 2^16*(k:ℝ) := by
  have least := fixed_global_least hk
  have valid : FixedGlobal k (SameSizeBest k) := least.1
  have lower := fixed_min hk valid
  refine ⟨?_,least.2 (global_to_fixed hk (best_exists hk).1),(linear_order k hk).2⟩
  by_cases small : k<8
  · have le : (k:ℝ)<8 := by exact_mod_cast small
    linarith only [le,lower,one_cap (k/2)]
  by_cases mid : k ≤ 91000
  · have le : (k:ℝ) ≤ 91000 := by exact_mod_cast mid
    have l := (monotone_cap (show 4 ≤ k/2 by omega)).trans lower
    rw [show cap 4 = (27*r-25)/7 by rfl] at l
    linarith only [le,l,rL]
  have lo : (91000:ℝ)<k := by exact_mod_cast (show 91000<k by omega)
  have strict := GridProof.exact_lower (k:=k) (K:=SameSizeBest k) (by omega)
    (fun p q a b => valid (fixed_layout p a) (fixed_layout q b))
  linarith only [lo,strict]

end Oct.LocalBound
#print axioms Oct.LocalBound.fixed_local_least
#print axioms Oct.LocalBound.fixed_global_least
#print axioms Oct.LocalBound.fixed_linear
