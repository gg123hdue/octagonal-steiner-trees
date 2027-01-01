import OctProximityExclude
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Proximity
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D S m : ℝ}

theorem no_turn (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Survey P Q D S)
    (ma : a ∈ P) (mb : b ∈ Q) (j : Frame a x d f g k) (w : Frame b y d g f m)
    (la : Giant a S) (pb : Medium b S) (base : dist x y ≤ 128*S) :
    a.scale/2 ≠ k := by
  intro eq
  subst k
  have pa := la.medium (hd.trans_le ds)
  obtain ⟨v,n,_,e⟩ := j.beyond
  obtain ⟨z,near,c,mc,pc,i,h⟩ := wide_fit p q ma e pq qp survey la hd ds
  rcases h with h|h
  · have clip := rail_cost q pq hd ds ma e pa (by rw [dist_comm];exact near)
      (h.railShot mc) (long_pos c.pos)
    have reach := (h.railShot mc).flip
    let far := go z (-f) (long c.scale)
    have nearby : dist y far ≤ 512*S := by
      have cost := rail_cost p qp hd ds mc h pc near (e.railShot ma) (long_pos a.pos)
      have approx : dist y (go z (-f) (long a.scale)) ≤ 256*S := by
        have r := shift_dist (go x f (long a.scale)) z (-f) (long a.scale)
        rw [go_back] at r
        linarith [dist_triangle y x (go z (-f) (long a.scale)),dist_comm x y]
      have estimate : |long a.scale-long c.scale| ≤ 256*S := by rw [abs_le];constructor <;> linarith
      unfold far
      linarith [go_gap z e.geom.nf (long a.scale) (long c.scale),
        dist_triangle y (go z (-f) (long a.scale)) (go z (-f) (long c.scale))]
    have actual : far=y := by
      by_contra ne
      have lower := node_bound q mb w (h.rail_hub mc).vertex (Ne.symm ne)
      linarith [show 16384*S < b.scale from pb]
    change Shot Q far (- -f) _ at reach
    rw [actual,neg_neg] at reach
    have hit := (w.tipShot mb).unique q reach j.geom.nf w.pos (long_pos c.pos)
    have z0 : go y f (long c.scale) = z := by
      rw [← actual];unfold far;simpa using go_back z (-f) (long c.scale)
    have invalid : Hub Q (go y f m) := by rw [hit,z0];exact ⟨_,mc,h.point⟩
    exact invalid.not_site q (q.tree.cover.member mb w.tip.mark)
  exact no_outer_split p q hd ds pq qp survey ma mb mc j w h pa pb pc base near

theorem fit_directed (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Survey P Q D S)
    (ma : a ∈ P) (j : Frame a x d f g k) (la : Giant a S) :
    ∃ y, dist x y ≤ 128*S ∧ ∃ b ∈ Q, Medium b S ∧ ∃ m, Frame b y d f g m := by
  obtain ⟨y,base,b,mb,pb,m,w⟩ := wide_fit p q ma j pq qp survey la hd ds
  rcases w with w|w
  · exact ⟨_,base,_,mb,pb,m,w⟩
  exfalso
  have pa := la.medium (hd.trans_le ds)
  obtain ⟨v,n,e⟩ := (outer_reach j).resolve_left (Ne.symm (no_turn p q hd ds pq qp survey ma mb j w la pb base))
  obtain ⟨z,near,c,mc,pc,i,h⟩ := wide_fit p q ma e pq qp survey la hd ds
  rcases h with h|h
  · have clip := rail_cost q pq hd ds ma e pa (by rw [dist_comm];exact near)
      (h.railShot mc) (long_pos c.pos)
    have reach := (h.railShot mc).flip
    let far := go z (-f) (long c.scale)
    have nearby : dist y far ≤ 512*S := by
      have cost := rail_cost p qp hd ds mc h pc near (e.railShot ma) (long_pos a.pos)
      have approx : dist y (go z (-f) (long a.scale)) ≤ 256*S := by
        have r := shift_dist (go x f (long a.scale)) z (-f) (long a.scale)
        rw [go_back] at r
        linarith [dist_triangle y x (go z (-f) (long a.scale)),dist_comm x y]
      have estimate : |long a.scale-long c.scale| ≤ 256*S := by rw [abs_le];constructor <;> linarith
      unfold far
      linarith [go_gap z e.geom.nf (long a.scale) (long c.scale),
        dist_triangle y (go z (-f) (long a.scale)) (go z (-f) (long c.scale))]
    have actual : far=y := by
      by_contra ne
      have lower := node_bound q mb w (h.rail_hub mc).vertex (Ne.symm ne)
      linarith [show 16384*S < b.scale from pb]
    change Shot Q far (- -f) _ at reach
    rw [actual,neg_neg] at reach
    have hit := (w.tipShot mb).unique q reach j.geom.nf w.pos (long_pos c.pos)
    have z0 : go y f (long c.scale) = z := by
      rw [← actual];unfold far;simpa using go_back z (-f) (long c.scale)
    have invalid : Hub Q (go y f m) := by rw [hit,z0];exact ⟨_,mc,h.point⟩
    exact invalid.not_site q (q.tree.cover.member mb w.tip.mark)
  exact (no_turn p q hd ds pq qp survey ma mc e h la pc near) rfl

end Oct.Proximity
#print axioms Oct.Proximity.fit_directed
