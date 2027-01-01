import OctWidthCluster
import OctNarrowRecovery
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Narrow.Width
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


variable {n : ℕ}

open Oct.Model Metric


variable {M : ℝ}

theorem cluster_layout (p : Layout s A P) (q : Layout t B Q)
    (hs : BoundedSteps s (hausdorffDist (ink P) (ink Q)) M)
    (ht : BoundedSteps t (hausdorffDist (ink P) (ink Q)) M) :
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      209 * max (38*hausdorffDist (ink P) (ink Q)) (M+11/2*hausdorffDist (ink P) (ink Q)) := by
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (compact p).2.1.nonempty (compact q).2.1.nonempty
    (compact p).1.isBounded (compact q).1.isBounded
  let D := Metric.hausdorffDist (ink P) (ink Q)
  have dn : 0 ≤ D := Metric.hausdorffDist_nonneg
  rcases dn.eq_or_lt with z|pos
  · have same := ((compact p).1.isClosed.hausdorffDist_zero_iff_eq (compact q).1.isClosed finite).mp z.symm
    rw [Recover.terminals_eq p q same,Metric.hausdorffDist_self_zero];exact mul_nonneg (by norm_num) (le_max_of_le_left (mul_nonneg (by norm_num) dn))
  have reach {C E : Set Plane} (ce : Metric.hausdorffEDist C E ≠ ⊤) (co : IsCompact E) (hn : E.Nonempty)
      (eq : D = Metric.hausdorffDist C E) (z : Plane) (h : z ∈ C) : ∃ y ∈ E, dist z y ≤ D := by
    obtain ⟨y,my,e⟩ := co.exists_isMinOn hn ((continuous_const (y:=z)).dist continuous_id).continuousOn
    refine ⟨_,my,?_⟩
    by_contra! hi
    obtain ⟨w,hw,low⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt h (eq ▸ hi) ce
    exact low.not_ge (e hw)
  have pq : Near P Q D := reach finite (compact q).1 (compact q).2.1.nonempty rfl
  have qp : Near Q P D := reach (by rw [Metric.hausdorffEDist_comm];exact finite)
    (compact p).1 (compact p).2.1.nonempty Metric.hausdorffDist_comm
  let S := max (38*D) (M+11/2*D)
  have ds : 38*D ≤ S := le_max_left _ _
  have ws : M+11/2*D ≤ S := le_max_right _ _
  have pr : RodSurvey P Q D S := survey p q pq qp pos ds ws ht
  have qr : RodSurvey Q P D S := survey q p qp pq pos ds ws hs
  exact Metric.hausdorffDist_le_of_mem_dist (by change 0 ≤ 209*S;linarith only [ds,pos])
    (fun _ hx => rod_terminal p q pos ds pq qp pr qr hx)
    (fun _ hy => rod_terminal q p pos ds qp pq qr pr hy)

theorem cluster_images {X Y : Set Plane} (lo : 2 ≤ s.card) (lo' : 2 ≤ t.card)
    (xs : Exact s) (xt : Exact t) (cs : ConnectedOpt s X) (ct : ConnectedOpt t Y)
    (hs : BoundedSteps s (hausdorffDist X Y) M) (ht : BoundedSteps t (hausdorffDist X Y) M) :
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      209 * max (38*hausdorffDist X Y) (M+11/2*hausdorffDist X Y) := by
  obtain ⟨_,_,p,rfl⟩ := (every_connected lo xs).mp cs
  obtain ⟨_,_,q,rfl⟩ := (every_connected lo' xt).mp ct
  exact cluster_layout p q hs ht

end Oct.Narrow.Width
#print axioms Oct.Narrow.Width.cluster_images
