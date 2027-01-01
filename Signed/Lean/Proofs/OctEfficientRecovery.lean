import OctEfficientCount
import OctEfficientTerminal
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Oct.Narrow.Efficient
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


variable {n : ℕ}

open Oct.Model Metric

open Oct.Narrow.Width

variable {M : ℝ}

theorem recover (p : Layout s A P) (q : Layout t B Q)
    (space : 51*hausdorffDist (ink P) (ink Q) ≤ S)
    (left : ∀ d, 0 < d → d = hausdorffDist (ink P) (ink Q) →
      Near P Q d → Near Q P d → Sampling P Q d S)
    (right : ∀ d, 0 < d → d = hausdorffDist (ink P) (ink Q) →
      Near Q P d → Near P Q d → Sampling Q P d S) :
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ 15*S := by
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (compact p).2.1.nonempty (compact q).2.1.nonempty
    (compact p).1.isBounded (compact q).1.isBounded
  let D := Metric.hausdorffDist (ink P) (ink Q)
  have dn : 0 ≤ D := Metric.hausdorffDist_nonneg
  rcases dn.eq_or_lt with z|pos
  · have same := ((compact p).1.isClosed.hausdorffDist_zero_iff_eq (compact q).1.isClosed finite).mp z.symm
    rw [Recover.terminals_eq p q same,Metric.hausdorffDist_self_zero];linarith only [space,dn]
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
  have pr : Sampling P Q D S := left D pos rfl pq qp
  have qr : Sampling Q P D S := right D pos rfl qp pq
  exact Metric.hausdorffDist_le_of_mem_dist (by linarith only [space,pos])
    (fun _ hx => rod_terminal p q pos space pq qp pr qr hx)
    (fun _ hy => rod_terminal q p pos space qp pq qr pr hy)

theorem from_count (p : Layout s A P) (q : Layout t B Q)
    (lp : Count P (hausdorffDist (ink P) (ink Q)) ≤ n)
    (lq : Count Q (hausdorffDist (ink P) (ink Q)) ≤ n) :
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      (765+165/2*(n:ℝ))*hausdorffDist (ink P) (ink Q) := by
  let D := hausdorffDist (ink P) (ink Q)
  have nn : 0 ≤ D := hausdorffDist_nonneg
  have nn' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) nn
  let S := 51*D+11/2*n*D
  have space : 51*D ≤ S := by unfold S;linarith only [nn']
  have bill : 11/2*n*D ≤ S-51*D := by unfold S;linarith
  have h := recover p q space
    (fun d hd r pq qp => by subst d; exact count_cover p pq qp hd lq bill)
    (fun d hd r qp pq => by subst d; exact count_cover q qp pq hd lp bill)
  convert h using 1
  unfold S D
  ring

theorem from_components (p : Layout s A P) (q : Layout t B Q)
    (hs : BoundedSteps s (hausdorffDist (ink P) (ink Q)) M)
    (ht : BoundedSteps t (hausdorffDist (ink P) (ink Q)) M)
    (nn : 0 ≤ M) :
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      15*M + 832*hausdorffDist (ink P) (ink Q) := by
  let D := hausdorffDist (ink P) (ink Q)
  have nd : 0 ≤ D := hausdorffDist_nonneg
  let S := M+832/15*D
  have space : 51*D ≤ S := by unfold S;linarith only [nn,nd]
  have bill (hd : 0 < D) : M+446/100*D < S-51*D := by unfold S;linarith
  have h := recover p q space
    (fun d hd r pq qp => by subst d; exact cluster_cover p q pq qp hd nn (bill hd) ht)
    (fun d hd r qp pq => by subst d; exact cluster_cover q p qp pq hd nn (bill hd) hs)
  convert h using 1
  unfold S D
  ring

end Oct.Narrow.Efficient
#print axioms Oct.Narrow.Efficient.from_components
#print axioms Oct.Narrow.Efficient.from_count
