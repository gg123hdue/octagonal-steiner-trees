import OctAlignedPair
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

theorem not_point (p : Eligible k s X) (v : Plane) (many : 2 ≤ s.card)
    (sep : Spaced s (Metric.hausdorffDist X {v})) : False := by
  obtain ⟨⟨w,mw⟩,subX,co⟩ := p.data
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (show X.Nonempty from ⟨w,subX mw⟩) (Set.singleton_nonempty v)
    co.isBounded isCompact_singleton.isBounded
  have bound (u : Plane) (mu : u ∈ s) : dist u v ≤ Metric.hausdorffDist X {v} := by
    by_contra! lt
    obtain ⟨y,rfl',hy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (subX mu) lt finite
    rw [Set.mem_singleton_iff.mp rfl'] at hy
    exact (lt_irrefl _ hy).elim
  obtain ⟨a,ma,b,mb,ne⟩ := Finset.one_lt_card.mp many
  have tr := dist_triangle a v b
  have pos := dist_pos.mpr ne
  linarith only [sep _ ma _ mb ne,bound a ma,bound b mb,dist_comm b v,pos,tr]

theorem window_split (w : Window k s t' X Y) :
    (∃ a b : Plane, s={a} ∧ X={a} ∧ t'={b} ∧ Y={b}) ∨
    (∃ (A B : Assembly.Matrix) (P Q : List Block), Layout s A P ∧ Layout t' B Q ∧
      X=ink P ∧ Y=ink Q ∧ Room P (Metric.hausdorffDist X Y) ∧ Room Q (Metric.hausdorffDist X Y)) := by
  have hx := w.xgap
  have hy := w.ygap
  rcases w.left with ⟨a,rfl,rfl⟩|⟨lo,hi,e,opt⟩
  · rcases w.right with ⟨b,rfl,rfl⟩|⟨lo',_⟩
    · exact .inl ⟨_,_,rfl,rfl,rfl,rfl⟩
    rw [Metric.hausdorffDist_comm] at hy
    exact (not_point w.right a lo' hy).elim
  rcases w.right with ⟨b,rfl,rfl⟩|⟨lo',hi',e',opt'⟩
  · exact (not_point w.left b lo hx).elim
  obtain ⟨A,P,p,px⟩ := (every_connected lo e).mp opt
  obtain ⟨B,Q,q,qy⟩ := (every_connected lo' e').mp opt'
  exact .inr ⟨_,_,_,_,p,q,px,qy,(intrinsic p.incidence).mpr hx,(intrinsic q.incidence).mpr hy⟩

theorem Window.forward (w : Window k s t' X Y) :
    Metric.hausdorffDist X Y ≤ Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) := by
  rcases window_split w with ⟨a,b,rfl,rfl,rfl,rfl⟩|⟨A,B,P,Q,p,q,rfl,rfl,lp,lq⟩
  · simp
  exact LocalBound.forward p q lp lq

theorem Window.card (w : Window k s t' X Y) : s.card=t'.card := by
  rcases window_split w with ⟨a,b,rfl,rfl,rfl,rfl⟩|⟨A,B,P,Q,p,q,rfl,rfl,lp,lq⟩
  · simp
  have hd : 0 ≤ Metric.hausdorffDist (ink P) (ink Q) := Metric.hausdorffDist_nonneg
  rcases hd.eq_or_lt with h|h
  · have e := local_images w.left w.right w.xgap w.ygap
    rw [← h,mul_zero] at e
    have fs : (s : Set Plane).Nonempty := (Finset.coe_nonempty.mpr w.left.data.1)
    have ft : (t' : Set Plane).Nonempty := (Finset.coe_nonempty.mpr w.right.data.1)
    have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded fs ft
      s.finite_toSet.isBounded t'.finite_toSet.isBounded
    have eq := (s.finite_toSet.isClosed.hausdorffDist_zero_iff_eq t'.finite_toSet.isClosed finite).mp
      (le_antisymm e Metric.hausdorffDist_nonneg)
    rw [Finset.coe_injective eq]
  have back := direct_near q p
  rw [Metric.hausdorffDist_comm] at back
  exact (same_count p q h (direct_near p q) back lp lq).1

/-- In the separated regime the unmarked geometry and the
recovered site set have sharp two-sided bounds. -/
theorem Window.comparison (w : Window k s t' X Y) :
    s.card=t'.card ∧ Metric.hausdorffDist X Y ≤ Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) ∧
      Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) ≤ cap (k/2)*Metric.hausdorffDist X Y :=
  ⟨w.card,w.forward,local_images w.left w.right w.xgap w.ygap⟩

end Oct.LocalBound
#print axioms Oct.LocalBound.Window.comparison
