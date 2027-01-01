import OctAlignedMinimum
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

theorem fixed_gap (p : Layout s A P) (q : Layout s B Q)
    (lp : Room P (Metric.hausdorffDist (ink P) (ink Q))) :
    ink P = ink Q := by
  have lq := (intrinsic q.incidence).mpr ((intrinsic p.incidence).mp lp)
  have d := forward p q lp lq
  rw [Metric.hausdorffDist_self_zero] at d
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (compact p).2.1.nonempty (compact q).2.1.nonempty
    (compact p).1.isBounded (compact q).1.isBounded
  exact ((compact p).1.isClosed.hausdorffDist_zero_iff_eq (compact q).1.isClosed finite).mp
    (le_antisymm d Metric.hausdorffDist_nonneg)

/-- Distinct minimizing images on identical sharp data are uniformly
separated by a distance depending on the sites alone. -/
theorem image_gap (lo : 2 ≤ s.card) (xs : Exact s) (cx : ConnectedOpt s X)
    (cy : ConnectedOpt s Y) (ne : X ≠ Y) :
    ∃ v ∈ s, ∃ w ∈ s, v ≠ w ∧ dist v w < 80 * Metric.hausdorffDist X Y := by
  obtain ⟨A,P,p,rfl⟩ := (every_connected lo xs).mp cx
  obtain ⟨B,Q,q,rfl⟩ := (every_connected lo xs).mp cy
  by_contra! h
  exact ne (fixed_gap p q ((intrinsic p.incidence).mpr h))

theorem retain_blocks (p : Layout s A P) (q : Layout t' B Q)
    (lp : Room P (Metric.hausdorffDist (ink P) (ink Q)))
    (lq : Room Q (Metric.hausdorffDist (ink P) (ink Q))) :
    ∃ F : Plane → Plane, CloseTo s t' F (Metric.hausdorffDist (ink P) (ink Q)) ∧
      Set.BijOn F ↑s ↑t' ∧ (siteFamily P).image (fun U => U.image F) = siteFamily Q ∧
      (∀ G, CloseTo s t' G (Metric.hausdorffDist (ink P) (ink Q)) → Set.EqOn F G ↑s) ∧
      ∀ v ∈ s, dist v (F v) ≤ Metric.hausdorffDist (↑s : Set Plane) ↑t' := by
  have hd : 0 ≤ Metric.hausdorffDist (ink P) (ink Q) := Metric.hausdorffDist_nonneg
  rcases hd.eq_or_lt with e|pos
  · have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (compact p).2.1.nonempty (compact q).2.1.nonempty
      (compact p).1.isBounded (compact q).1.isBounded
    have same := ((compact p).1.isClosed.hausdorffDist_zero_iff_eq (compact q).1.isClosed finite).mp e.symm
    obtain ⟨rfl,eq⟩ := (unmarked_iff p q).mp same
    refine ⟨id,?_,Set.bijOn_id _,?_,?_,?_⟩
    · exact fun v mv => ⟨mv,by simp [← e]⟩
    · rw [show (fun U : Finset Plane => U.image id) = id from funext (fun _ => image_id),image_id,eq]
    · intro G price v mv
      have c := (price v mv).2
      rw [← e,mul_zero] at c
      exact dist_eq_zero.mp (le_antisymm c dist_nonneg)
    intro v _
    simp
  have back := direct_near q p
  rw [Metric.hausdorffDist_comm] at back
  exact named_bijection p q pos (direct_near p q) back lp lq

end Oct.LocalBound
#print axioms Oct.LocalBound.image_gap
#print axioms Oct.LocalBound.retain_blocks
