import OctAlignedLipschitz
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

variable {F : Plane → Plane}

def CloseTo (s t : Finset Plane) (F : Plane → Plane) (D : ℝ) :=
  ∀ v ∈ s, F v ∈ t ∧ dist v (F v) ≤ 3*D

theorem select_site (p : Layout s A P) (q : Layout t' B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D) :
    ∃ F, CloseTo s t' F D := by
  have take (v : Plane) : ∃ w, v ∈ s → w ∈ t' ∧ dist v w ≤ 3*D := by
    by_cases h : v ∈ s
    · obtain ⟨a,ma,m⟩ := (p.tree.cover v).mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      rw [← check_terminals] at hi
      obtain ⟨b,mb,c,sc,n⟩ := get_match p q hd pq qp lp lq ma (.inl rfl)
      exact ⟨_,fun _ => ⟨q.tree.cover.member mb (mark_of_tip sc hi),n.fit.ends _ hi⟩⟩
    exact ⟨v,fun e => (h e).elim⟩
  choose F h using take
  exact ⟨F,h⟩

theorem CloseTo.same (f : CloseTo s t' F D) (hd : 0<D) (gap : Spaced t' D)
    (iv : i ∈ s) (jv : j ∈ t') (close : dist i j ≤ 3*D) : F i = j := by
  by_contra ne
  have den := f i iv
  linarith only [hd,close,den.2,gap _ den.1 _ jv ne,dist_triangle (F i) i j,dist_comm i (F i)]

theorem CloseTo.left_inverse {G : Plane → Plane} (f : CloseTo s t' F D)
    (g : CloseTo t' s G D) (hd : 0<D) (gap : Spaced s D) (h : i ∈ s) : G (F i) = i :=
  g.same hd gap (f i h).1 h (by rw [dist_comm];exact (f i h).2)

theorem family_map (p : Layout s A P) (q : Layout t' B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (f : CloseTo s t' F D) {U : Finset Plane} (h : U ∈ siteFamily P) :
    U.image F ∈ siteFamily Q := by
  obtain ⟨a,ma,rfl⟩ := mem_siteFamily.mp h
  obtain ⟨b,mb,c,sc,n⟩ := get_match p q hd pq qp lp lq ma (.inl rfl)
  have paired (i : Plane) (hi : i ∈ Model.six) : F (a.place i)=c.place i :=
    f.same hd ((intrinsic q.incidence).mp lq)
      (p.tree.cover.member ma (Recover.site _ hi)) (q.tree.cover.member mb (mark_of_tip sc hi))
      (n.fit.ends _ hi)
  refine mem_siteFamily.mpr ⟨b,mb,?_⟩
  rw [← sc,Block.sites,Block.sites,image_image,← check_terminals]
  apply image_congr
  intro i hi
  exact (paired _ hi).symm

theorem named_bijection (p : Layout s A P) (q : Layout t' B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D) :
    ∃ F : Plane → Plane, CloseTo s t' F D ∧ Set.BijOn F ↑s ↑t' ∧
      (siteFamily P).image (fun U => U.image F) = siteFamily Q ∧
      (∀ G, CloseTo s t' G D → Set.EqOn F G ↑s) ∧
      ∀ v ∈ s, dist v (F v) ≤ Metric.hausdorffDist (↑s : Set Plane) ↑t' := by
  obtain ⟨F,f⟩ := select_site p q hd pq qp lp lq
  obtain ⟨G,g⟩ := select_site q p hd qp pq lq lp
  have h := (intrinsic p.incidence).mp lp
  have h' := (intrinsic q.incidence).mp lq
  have left {v} (m : v ∈ s) := f.left_inverse g hd h m
  have right {v} (m : v ∈ t') := g.left_inverse f hd h' m
  refine ⟨F,f,⟨fun v m => (f v m).1,?_,?_⟩,?_,?_,?_⟩
  · intro v m w n e
    exact (left m).symm.trans ((congrArg G e).trans (left n))
  · exact fun v m => ⟨_,(g _ m).1,right m⟩
  · ext U
    constructor
    · intro m
      obtain ⟨W,h,rfl⟩ := mem_image.mp m
      exact family_map p q hd pq qp lp lq f h
    intro m
    refine mem_image.mpr ⟨_,family_map q p hd qp pq lq lp g m,?_⟩
    obtain ⟨b,mb,rfl⟩ := mem_siteFamily.mp m
    rw [image_image]
    calc
      _ = b.sites.image id := image_congr (fun v hv => right (q.tree.cover.member mb hv))
      _ = b.sites := image_id
  · exact fun H k v hv => f.same hd h' hv (k v hv).1 (k v hv).2
  exact fun v m => site_bound p q hd lq v m _ (f v m).1 (f v m).2

theorem same_count (p : Layout s A P) (q : Layout t' B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D) :
    s.card = t'.card ∧ P.length = Q.length := by
  obtain ⟨F,_,bij,_⟩ := named_bijection p q hd pq qp lp lq
  have eq : s.card = t'.card := by
    simpa only [Set.ncard_coe_finset] using bij.ncard_eq
  have hp := p.incidence.rank
  have hq := q.incidence.rank
  exact ⟨eq,by omega⟩

end Oct.LocalBound
#print axioms Oct.LocalBound.named_bijection
#print axioms Oct.LocalBound.same_count
