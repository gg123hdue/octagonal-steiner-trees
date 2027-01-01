import OctAlignedWindow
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

variable {k n : ℕ} {X Y : Set Plane}

theorem Eligible.reprice (p : Eligible k s X) (h : s.card ≤ 5*n+1) : Eligible n s X := by
  rcases p with m|⟨l,_,e,c⟩
  · exact .inl m
  exact .inr ⟨l,h,e,c⟩

theorem strict_cap (lo : 1 ≤ n) (hi : n ≤ 4) : cap (n-1) < cap n := by
  interval_cases n <;> norm_num [cap,u] <;> linarith only [rL,rH]

theorem min_card (w : Window k s t' X Y) (lo : 1 ≤ n) (hi : n ≤ 4)
    (pos : 0 < Metric.hausdorffDist X Y)
    (cost : cap n * Metric.hausdorffDist X Y ≤ Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane)) :
    10*n+1 ≤ s.card ∧ s.card=t'.card := by
  have eq := w.card
  refine ⟨?_,eq⟩
  by_contra! small
  have order : ∃ m : ℕ, s.card=5*m+1 := by
    rcases window_split w with ⟨a,b,h,_⟩|⟨A,B,P,Q,p,_⟩
    · exact ⟨0,by rw [h];simp⟩
    have rank := p.incidence.rank
    exact ⟨P.length,by omega⟩
  obtain ⟨m,rank⟩ := order
  have w' : Window (2*n-1) s t' X Y :=
    ⟨w.left.reprice (by omega),w.right.reprice (by omega),w.xgap,w.ygap⟩
  have e := cost.trans w'.comparison.2.2
  rw [show (2*n-1)/2 = n-1 by omega] at e
  exact (strict_cap lo hi).not_ge (le_of_mul_le_mul_right e pos)

def Attained (n h : ℕ) := ∃ (k : ℕ) (s t : Finset Plane) (X Y : Set Plane),
  Window k s t X Y ∧ 0 < Metric.hausdorffDist X Y ∧ s.card=h ∧ t.card=h ∧
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane)=cap n*Metric.hausdorffDist X Y

theorem first_order (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 4) :
    IsLeast {h : ℕ | Attained n h} (10*n+1) := by
  refine ⟨?_,?_⟩
  · obtain ⟨s,t,A,B,P,Q,p,q,hp,hq,lp,lq,d,e⟩ := Example.attaining n lo hi
    have sp := p.incidence.rank
    have sq := q.incidence.rank
    refine ⟨2*n,s,t,ink P,ink Q,⟨eligible_of_layout p hp.le,eligible_of_layout q hq.le,?_,?_⟩,
      by rw [d];exact Example.err_pos,by omega,by omega,by rw [d,e]⟩
    · rw [d];exact (intrinsic p.incidence).mp lp
    rw [d];exact (intrinsic q.incidence).mp lq
  rintro h ⟨k,s,t,X,Y,w,pos,rfl,_,e⟩
  exact (min_card w lo hi pos e.ge).1

end Oct.LocalBound
#print axioms Oct.LocalBound.first_order
