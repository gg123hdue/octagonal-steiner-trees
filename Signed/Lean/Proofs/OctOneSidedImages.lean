import OctOneSided
import OctRecoveryOrder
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

variable {k : ℕ} {X Y : Set Plane}

theorem read_resolution (p : Layout s A P) (large : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1024*D ≤ dist x y) :
    Resolved P D := by
  intro a ma
  have pair : dist (a.place p₀) (a.place p₁) = a.scale := by rw [a.lengths,d01,mul_one]
  have ne : a.place p₀ ≠ a.place p₁ := dist_pos.mp (by rw [pair];exact a.pos)
  rw [← pair]
  exact large _ (p.tree.cover.member ma (Recover.site _ (by simp [Model.six]))) _
    (p.tree.cover.member ma (Recover.site _ (by simp [Model.six]))) ne

theorem resolved_order (p : Layout s A P) (q : Layout t' B Q)
    (large : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1024*Metric.hausdorffDist (ink P) (ink Q) ≤ dist x y) :
    s.card ≤ t'.card := by
  have h := p.incidence.rank
  have j := q.incidence.rank
  rcases (show 0 ≤ Metric.hausdorffDist (ink P) (ink Q) from Metric.hausdorffDist_nonneg).eq_or_lt with e|pos
  · have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (compact p).2.1.nonempty (compact q).2.1.nonempty
      (compact p).1.isBounded (compact q).1.isBounded
    have same := ((compact p).1.isClosed.hausdorffDist_zero_iff_eq (compact q).1.isClosed finite).mp e.symm
    exact le_of_eq (congrArg Finset.card (terminals_eq p q same))
  have qp := direct_near q p
  rw [Metric.hausdorffDist_comm] at qp
  have le := cannot_drop p q pos (direct_near p q) qp (read_resolution p large)
  omega

theorem automatic_window (lo : 2 ≤ t'.card) (bound : t'.card ≤ s.card)
    (xs : Exact s) (xt : Exact t') (cs : ConnectedOpt s X) (ct : ConnectedOpt t' Y)
    (large : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1024*Metric.hausdorffDist X Y ≤ dist x y) :
    Window ((s.card-1)/5) s t' X Y := by
  obtain ⟨A,P,p,rfl⟩ := (every_connected (lo.trans bound) xs).mp cs
  obtain ⟨B,Q,q,rfl⟩ := (every_connected lo xt).mp ct
  have h := p.incidence.rank
  have j := q.incidence.rank
  obtain ⟨rp,rq⟩ := one_sided p q (read_resolution p large) (by omega)
  exact ⟨eligible_of_layout p (by omega),eligible_of_layout q (by omega),
    (intrinsic p.incidence).mp rp,(intrinsic q.incidence).mp rq⟩

theorem one_input (lo : 2 ≤ t'.card) (bound : t'.card ≤ s.card)
    (xs : Exact s) (xt : Exact t') (cs : ConnectedOpt s X) (ct : ConnectedOpt t' Y)
    (large : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1024*Metric.hausdorffDist X Y ≤ dist x y) :
    s.card=t'.card ∧ Metric.hausdorffDist X Y ≤ Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) ∧
      Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) ≤
      cap ((s.card-1)/5/2)*Metric.hausdorffDist X Y :=
  (automatic_window lo bound xs xt cs ct large).comparison

end Oct.LocalBound
#print axioms Oct.LocalBound.resolved_order
#print axioms Oct.LocalBound.one_input
