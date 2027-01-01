import OctNearPair
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Oct.NearBlocks
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
variable {s t l r' : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {D R : ℝ}

open Oct.Proximity
local notation "V" => ℝ × ℝ
variable {S k l m i : ℝ} {d f g : V} {w z' : Plane}

/-- The main uses of the number of blocks are in this radius, needed
to reach one of the disjoint large pieces of the drawing. -/
def Rad (P : List Block) (D : ℝ) : ℝ := D+256*(P.length : ℝ)*D

theorem get_survey (q : Layout t B Q) (hd : 0 < D) (pq : Near P Q D)
    (large : ∃ b ∈ Q, 64*D < b.scale) (u : Rad Q D ≤ S) : Survey P Q D S := by
  intro z hz
  obtain ⟨y,hy,close⟩ := pq z hz
  obtain ⟨b,mb,big,w,hw,e⟩ := seek_ink q hd large hy
  exact ⟨b,mb,big,w,hw,((dist_triangle _ y _).trans (add_le_add close e)).trans u⟩

theorem get_small (p : Layout s A P) (sm : ¬∃ b ∈ P, 64*D < b.scale)
    (u : Rad P D ≤ S) (hx : x ∈ ink P) (hy : y ∈ ink P) (near : dist y z ≤ D) :
    dist x z ≤ S := by
  push Not at sm
  have d := small_diam p sm hx hy
  unfold Rad at u
  linarith only [dist_triangle x y z,u,near,d]

/-- Frame matching is required only at a scale exceeding a multiple of
the largest small-component radius. -/
def MatchingRule (P Q : List Block) (D S : ℝ) :=
  Survey P Q D S → Survey Q P D S → Matches P Q S

theorem from_nearest (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D) (ds : D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (pr : Rad P D ≤ S) (qr : Rad Q D ≤ S)
    (matchers : MatchingRule Q P D S) (hx : x ∈ s) :
    ∃ y ∈ t, dist x y ≤ 3221225473*S := by
  have pos := hd.trans_le ds
  have x' : x ∈ ink P := (compact p).2.2.1 hx
  obtain ⟨w,hw,low⟩ := pq x x'
  have n : t.Nonempty := Finset.card_pos.mp (by have := Images.two q; omega)
  obtain ⟨y,hy⟩ := n
  have y' : y ∈ ink Q := (compact q).2.2.1 hy
  by_cases lp : ∃ b ∈ P, 64*D < b.scale
  · obtain ⟨a,ma,ha⟩ := ink_cloud.mp hw
    by_cases huge : 1073741824*S < a.scale
    · have lq : ∃ c ∈ Q, 64*D < c.scale := ⟨a,ma,by linarith only [huge,ds,hd]⟩
      have f : Matches Q P S := matchers (get_survey p hd qp lp pr) (get_survey q hd pq lq qr)
      obtain ⟨v,hv,e⟩ := big_part p f pos.le ma huge ha hx
        (by rw [dist_comm];exact low.trans ds)
      exact ⟨v,q.tree.cover.member ma hv,by rw [dist_comm]; linarith only [e,pos]⟩
    obtain ⟨v,hv⟩ := site_exists a
    refine ⟨v,q.tree.cover.member ma hv,?_⟩
    have d := (part_sharp ha (sites_part a hv)).trans
      (mul_le_mul_of_nonneg_right (show 2+u ≤ 3 by unfold u; linarith [r_hi]) a.pos.le)
    linarith only [low,ds,huge,d,dist_triangle x w v]
  obtain ⟨v,hv,e⟩ := qp y y'
  have d := get_small p lp pr x' hv (z:=y) (by rw [dist_comm];exact e)
  exact ⟨y,hy,by linarith only [pos,d]⟩

theorem from_matches (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D) (ds : D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (pr : Rad P D ≤ S) (qr : Rad Q D ≤ S)
    (forward : MatchingRule P Q D S) (backward : MatchingRule Q P D S) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ 3221225473*S :=
  Metric.hausdorffDist_le_of_mem_dist (by linarith only [ds,hd])
    (fun _ hx => from_nearest p q hd ds pq qp pr qr backward hx)
    (fun _ hy => from_nearest q p hd ds qp pq qr pr forward hy)

end Oct.NearBlocks
#print axioms Oct.NearBlocks.from_matches
