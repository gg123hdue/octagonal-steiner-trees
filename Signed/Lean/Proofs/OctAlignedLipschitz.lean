import OctAligned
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

theorem site_bound (_p : Layout s A P) (q : Layout t' B Q) (hd : 0<D) (lq : Room Q D)
    (x : Plane) (hx : x ∈ s) (y : Plane) (hy : y ∈ t') (low : dist x y ≤ 3*D) :
    dist x y ≤ Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) := by
  by_contra! high
  have sx : (↑s : Set Plane).Nonempty := ⟨_,hx⟩
  have ty : (↑t' : Set Plane).Nonempty := ⟨_,hy⟩
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded sx ty
    s.finite_toSet.isBounded t'.finite_toSet.isBounded
  obtain ⟨z,mz,cost⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (show x ∈ (s : Set Plane) from hx)
    high finite
  have same := close_sites q lq hy mz
    (by linarith only [hd,low,cost,dist_triangle y x z,dist_comm y x])
  rw [same] at cost
  exact lt_irrefl _ cost

theorem part_near (p : Layout s A P) (q : Layout t' B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D) :
    Near P Q (Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane)) := by
  intro z mz
  obtain ⟨a,ma,h⟩ := NearBlocks.ink_cloud.mp mz
  obtain ⟨b,mb,c,sc,fit⟩ := get_match p q hd pq qp lp lq ma (.inl rfl)
  have al : Aligned a c (Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane)) := by
    intro i hi
    exact site_bound p q hd lq _ (p.tree.cover.member ma (Recover.site _ hi)) _
      (q.tree.cover.member mb (mark_of_tip sc hi)) (fit.fit.ends _ hi)
  obtain ⟨y,my,e⟩ := al.cover h
  have m : y ∈ part b := by unfold part;rw [← Block.trace_eq_of_sites c b sc];exact my
  exact ⟨y,part_in mb m,e⟩

theorem direct_near (p : Layout s A P) (q : Layout t' B Q) :
    Near P Q (Metric.hausdorffDist (ink P) (ink Q)) := by
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (compact p).2.1.nonempty (compact q).2.1.nonempty
    (compact p).1.isBounded (compact q).1.isBounded
  let D := Metric.hausdorffDist (ink P) (ink Q)
  have reach {C E : Set Plane} (ce : Metric.hausdorffEDist C E ≠ ⊤) (co : IsCompact E) (hn : E.Nonempty)
      (eq : D = Metric.hausdorffDist C E) (z : Plane) (h : z ∈ C) : ∃ y ∈ E, dist z y ≤ D := by
    obtain ⟨y,my,e⟩ := co.exists_isMinOn hn ((continuous_const (y:=z)).dist continuous_id).continuousOn
    refine ⟨_,my,?_⟩
    by_contra! hi
    obtain ⟨w,hw,low⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt h (eq ▸ hi) ce
    exact low.not_ge (e hw)
  exact reach finite (compact q).1 (compact q).2.1.nonempty rfl

theorem forward (p : Layout s A P) (q : Layout t' B Q)
    (lp : Room P (Metric.hausdorffDist (ink P) (ink Q)))
    (lq : Room Q (Metric.hausdorffDist (ink P) (ink Q))) :
    Metric.hausdorffDist (ink P) (ink Q) ≤ Metric.hausdorffDist (↑s : Set Plane) (↑t' : Set Plane) := by
  have hd : 0 ≤ Metric.hausdorffDist (ink P) (ink Q) := Metric.hausdorffDist_nonneg
  rcases hd.eq_or_lt with e|pos
  · rw [← e];exact Metric.hausdorffDist_nonneg
  have qp := direct_near q p
  rw [Metric.hausdorffDist_comm] at qp
  apply Metric.hausdorffDist_le_of_mem_dist Metric.hausdorffDist_nonneg
  · exact part_near p q pos (direct_near p q) qp lp lq
  rw [Metric.hausdorffDist_comm]
  exact part_near q p pos qp (direct_near p q) lq lp

end Oct.LocalBound
#print axioms Oct.LocalBound.forward
