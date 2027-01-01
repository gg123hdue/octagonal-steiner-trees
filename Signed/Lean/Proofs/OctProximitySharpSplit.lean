import OctProximitySharpFacing

/-! Identifying the diagonal even if a mark of degree two could
a priori subdivide a longer edge. -/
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

variable {D m n : ℝ} {d' g' : V} {c : Block}

theorem precise_rail (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (j : Frame a x d f g k) (w : Frame b y d f g m)
    (base : dist x y ≤ r*D) : dist (go x f (long a.scale)) (go y f (long b.scale)) ≤ r*D := by
  obtain ⟨_,_,_,e⟩ := j.beyond
  obtain ⟨_,_,_,h⟩ := w.beyond
  have left := bar p qp hd (j.railShot ma) j.geom.nf (long_pos a.pos) mb h.point (lq _ mb) base
    (by linarith [half_lt b.pos,lq _ mb])
  have right := bar q pq hd (w.railShot mb) j.geom.nf (long_pos b.pos) ma e.point (lp _ ma)
    (by rw [dist_comm];exact base) (by linarith [half_lt a.pos,lp _ ma])
  obtain ⟨z,proj,c,mc,i,match'⟩ := tripod p q hd pq lp lq ma e
  have far := proj.near
  have dist0 : |long a.scale-long b.scale| ≤ (19/2)*D := by rw [abs_le];constructor <;> linarith
  have room : dist (go x f (long a.scale)) (go y f (long b.scale)) ≤ (r+19/2)*D := by
    linarith [go_gap x j.geom.nf (long a.scale) (long b.scale),shift_dist x y f (long b.scale),
      dist_triangle (go x f (long a.scale)) (go x f (long b.scale)) (go y f (long b.scale))]
  have stop : go y f (long b.scale)=z := by
    by_contra bad
    have hit : Hub Q z := ⟨_,mc,match'.elim (·.point) (·.point)⟩
    have d1 := node_bound q mb h hit.vertex bad
    linarith [lq _ mb,mul_lt_mul_of_pos_right r_hi hd,
      dist_triangle (go y f (long b.scale)) (go x f (long a.scale)) z,dist_comm (go y f (long b.scale)) (go x f (long a.scale))]
  rw [stop];exact far

theorem sharp_split (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (j : Frame a x d f g k) (w : Frame b y d g f m)
    (base : dist x y ≤ r*D) : k ≠ a.scale/2 := by
  intro outside
  have torque := mul_lt_mul_of_pos_right r_hi hd
  obtain ⟨_,_,_,j'⟩ := j.beyond
  obtain ⟨z,near,c,mc,i,h⟩ := tripod p q hd pq lp lq ma j'
  have close := near.near
  rcases h with h|h
  · have far := precise_rail p q hd pq qp lp lq ma mc j' h close
    rw [go_back] at far
    have same : go z (-f) (long c.scale)=y := by
      by_contra bad
      have up := node_bound q mb w (h.rail_hub mc).vertex (Ne.symm bad)
      linarith [lq _ mb,dist_triangle y x (go z (-f) (long c.scale)),dist_comm x y]
    have moved := (h.railShot mc).flip
    rw [same,neg_neg] at moved
    have err := (w.tipShot mb).unique q moved j.geom.nf w.pos (long_pos c.pos)
    have joint := h.rail_hub mc
    have back : go y f m = z := by rw [err,← same];simpa using go_back z (-f) (long c.scale)
    exact (show Hub Q z from ⟨_,mc,h.point⟩).not_site q (back ▸ q.tree.cover.member mb w.tip.mark)
  obtain ⟨c',mc',n,hn,arm,hit,budget⟩ := short_facing p q hd pq qp lp lq ma mb mc j w base close h.point
  have jt : hub c' z := by
    have toe : Link c' (go y f m) (go (go y f m) f n) := .inl arm
    have mz := marks q mc' (q.tree.cover.member mb w.tip.mark) toe.here
    rw [← hit];exact ((edges_at toe).resolve_left (fun t => t.free mz)).2.2
  have inside : Link c' z (go y f m) := .inr (hit ▸ arm)
  have same := h.point.unique q mc h.base mc' inside.here
  subst c'
  have back : go y f m = go z (-f) n := by rw [← hit,go_back]
  have mark : Ordinary c (go y f m) := by
    rw [back] at inside ⊢
    rcases h.cover _ inside with e|e|e
    · exact (h.geom.dg (go_unique h.geom.ng h.geom.nd hn (half_pos c.pos) e).1.symm).elim
    · exact (h.geom.fg (go_unique h.geom.ng h.geom.nf hn (long_pos c.pos) e).1.symm).elim
    rw [e];exact h.tip
  rw [hit] at arm
  have diff : b ≠ c := by
    rintro rfl
    have line := only_tip w.tip.mark (.inl w.arm) (.inl arm)
    have bad := (go_unique (by rw [N_neg,j.geom.nf]) j.geom.nf w.pos hn
      ((go_back y f m).trans (line.trans hit.symm))).1
    have lost : f=0 := by
      simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg] at bad
      ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith
    have boom := j.geom.nf;rw [lost,N_zero] at boom;linarith
  obtain ⟨eq,price,price'⟩ := opposite_arm q.incidence mb mc diff w.tip mark w.arm arm w.pos hn
    (show N (-f) = 1 by rw [N_neg,j.geom.nf]) (by rw [← neg_sub,go_sub,smul_neg])
    (by rw [neg_neg,← hit,go_sub])
  obtain ⟨_,_,_,u⟩ := w.beyond
  have test := bar p qp hd (j.tipShot ma) j.geom.ng j.pos mb u.point (lq _ mb)
    base (by linarith [half_lt b.pos,lq _ mb])
  have upperA : long a.scale < 605/1000*a.scale := by unfold long;nlinarith only [r_hi,a.pos]
  have upperB : long b.scale < 605/1000*b.scale := by unfold long;nlinarith only [r_hi,b.pos]
  linarith [lq b mb]

end Oct.Proximity
#print axioms Oct.Proximity.sharp_split
