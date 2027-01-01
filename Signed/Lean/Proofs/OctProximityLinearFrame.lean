import OctProximityLinearFit

/-! The two large matched components facing one another use opposite
ordinary tips. The contact estimate contradicts their total length. -/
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

variable {S D m n : ℝ} {c : Block} {d' g' : V}

theorem survey_no_split (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 256*D≤S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Survey P Q D S)
    (ma : a ∈ P) (mb : b ∈ Q) (mc : c ∈ Q)
    (v : Frame a x d f g (a.scale/2)) (u : Frame b y d g f m) (w : Frame c z d' g' (-f) n)
    (pa : 320*S < a.scale) (pb : 128*S < b.scale) (pc : 128*S < c.scale)
    (base : dist x y ≤ 8*D) (close : dist (go x f (long a.scale)) z ≤ 8*D) : False := by
  obtain ⟨near,upper⟩ := survey_gap p q hd ds pq qp survey ma mb mc v u w pa pb pc base close
  have pos := (show 0 < S by linarith)
  have bound : 16*dist (go y f m) (go z (-f) n) < min b.scale c.scale := by
    exact lt_min (by linarith) (by linarith)
  have different : b ≠ c := by
    intro same;subst c
    have eq : go y f m = go z (-f) n := by
      by_contra bad
      linarith [b.spacing _ u.tip.mark _ w.tip.mark bad,pb]
    have e := only_tip u.tip.mark (.inl u.arm) (.inl (eq.symm ▸ w.arm))
    subst z
    have des := (go_unique v.geom.nf w.geom.ng u.pos w.pos eq).1
    have h : f=0 := by
      simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg] at des
      ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith
    have g0 := v.geom.nf;rw [h,N_zero] at g0;linarith
  obtain ⟨cost,ray,nr,db,dc⟩ := near_ordinary q.incidence mb mc different u.tip w.tip u.arm w.arm bound
  have h := congrArg N db
  have i := congrArg N dc
  change dist y (go y f m) = _ at h
  change dist z (go z (-f) n) = _ at i
  rw [dist_comm,go_dist _ v.geom.nf u.pos.le,N_smul,abs_of_pos (half_pos b.pos),nr] at h
  rw [dist_comm,go_dist _ w.geom.ng w.pos.le,N_smul,abs_of_pos (half_pos c.pos),N_neg,nr] at i
  have test := survey_rail p qp hd mb u (by linarith) base (v.tipShot ma) v.pos
  have maxB : long b.scale < 61/100*b.scale := by unfold long;nlinarith only [r_hi,b.pos]
  have maxA : long a.scale < 61/100*a.scale := by unfold long;nlinarith only [r_hi,a.pos]
  linarith [abs_le.mp cost,pa]

theorem survey_no_turn (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 256*D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Survey P Q D S)
    (ma : a ∈ P) (mb : b ∈ Q) (j : Frame a x d f g k) (w : Frame b y d g f m)
    (la : 320*S < a.scale) (pb : 128*S < b.scale) (base : dist x y ≤ 8*D) :
    a.scale/2 ≠ k := by
  intro eq
  subst k
  have pa : 80*D ≤ a.scale := by linarith
  obtain ⟨v,n,_,e⟩ := j.beyond
  obtain ⟨z,near,c,mc,pc,i,h⟩ := survey_fit p q hd ds qp survey ma e la
  rcases h with h|h
  · have clip := survey_rail q pq hd ma e pa (by rw [dist_comm];exact near)
      (h.railShot mc) (long_pos c.pos)
    have reach := (h.railShot mc).flip
    let far := go z (-f) (long c.scale)
    have nearby : dist y far ≤ 50*D := by
      have cost := survey_rail p qp hd mc h pc near (e.railShot ma) (long_pos a.pos)
      have approx : dist y (go z (-f) (long a.scale)) ≤ 16*D := by
        have r := shift_dist (go x f (long a.scale)) z (-f) (long a.scale)
        rw [go_back] at r
        linarith [dist_triangle y x (go z (-f) (long a.scale)),dist_comm x y]
      have estimate : |long a.scale-long c.scale| ≤ 17*D := by rw [abs_le];constructor <;> linarith
      unfold far
      linarith [go_gap z e.geom.nf (long a.scale) (long c.scale),
        dist_triangle y (go z (-f) (long a.scale)) (go z (-f) (long c.scale))]
    have actual : far=y := by
      by_contra ne
      have lower := node_bound q mb w (h.rail_hub mc).vertex (Ne.symm ne)
      linarith [pb,hd,ds]
    change Shot Q far (- -f) _ at reach
    rw [actual,neg_neg] at reach
    have hit := (w.tipShot mb).unique q reach j.geom.nf w.pos (long_pos c.pos)
    have z0 : go y f (long c.scale) = z := by
      rw [← actual];unfold far;simpa using go_back z (-f) (long c.scale)
    have invalid : Hub Q (go y f m) := by rw [hit,z0];exact ⟨_,mc,h.point⟩
    exact invalid.not_site q (q.tree.cover.member mb w.tip.mark)
  exact survey_no_split p q hd ds pq qp survey ma mb mc j w h la pb (by
    have rail := survey_rail p qp hd mc h pc near (e.tipShot ma) e.pos
    have hi : long c.scale < 61/100*c.scale := by unfold long;nlinarith [r_hi,c.pos]
    linarith [e.low.1]) base near

theorem survey_exact (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 256*D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Survey P Q D S)
    (ma : a ∈ P) (j : Frame a x d f g k) (la : 320*S < a.scale) :
    ∃ y, dist x y ≤ 8*D ∧ ∃ b ∈ Q, 128*S < b.scale ∧ ∃ m, Frame b y d f g m := by
  obtain ⟨y,base,b,mb,pb,m,w⟩ := survey_fit p q hd ds qp survey ma j la
  have sb : 128*S < b.scale := by
    have lim := w.elim (fun u => (show a.scale/4 ≤ long b.scale+17*D from le_trans (by linarith [half_lt a.pos]) (survey_rail p qp hd mb u pb base (j.railShot ma) (long_pos a.pos))))
      (fun u => le_trans j.low.1 (survey_rail p qp hd mb u pb base (j.tipShot ma) j.pos))
    have hi : long b.scale < 61/100*b.scale := by unfold long;nlinarith [r_hi,b.pos]
    linarith [j.low.1,half_lt a.pos]
  rcases w with w|w
  · exact ⟨_,base,_,mb,sb,m,w⟩
  exfalso
  have pa : 80*D ≤ a.scale := by linarith
  obtain ⟨v,n,e⟩ := (outer_reach j).resolve_left (Ne.symm (survey_no_turn p q hd ds pq qp survey ma mb j w la sb base))
  obtain ⟨z,near,c,mc,pc,i,h⟩ := survey_fit p q hd ds qp survey ma e la
  rcases h with h|h
  · have clip := survey_rail q pq hd ma e pa (by rw [dist_comm];exact near)
      (h.railShot mc) (long_pos c.pos)
    have reach := (h.railShot mc).flip
    let far := go z (-f) (long c.scale)
    have nearby : dist y far ≤ 50*D := by
      have cost := survey_rail p qp hd mc h pc near (e.railShot ma) (long_pos a.pos)
      have approx : dist y (go z (-f) (long a.scale)) ≤ 16*D := by
        have r := shift_dist (go x f (long a.scale)) z (-f) (long a.scale)
        rw [go_back] at r
        linarith [dist_triangle y x (go z (-f) (long a.scale)),dist_comm x y]
      have estimate : |long a.scale-long c.scale| ≤ 17*D := by rw [abs_le];constructor <;> linarith
      unfold far
      linarith [go_gap z e.geom.nf (long a.scale) (long c.scale),
        dist_triangle y (go z (-f) (long a.scale)) (go z (-f) (long c.scale))]
    have actual : far=y := by
      by_contra ne
      have lower := node_bound q mb w (h.rail_hub mc).vertex (Ne.symm ne)
      linarith [pb,hd,ds]
    change Shot Q far (- -f) _ at reach
    rw [actual,neg_neg] at reach
    have hit := (w.tipShot mb).unique q reach j.geom.nf w.pos (long_pos c.pos)
    have z0 : go y f (long c.scale) = z := by
      rw [← actual];unfold far;simpa using go_back z (-f) (long c.scale)
    have invalid : Hub Q (go y f m) := by rw [hit,z0];exact ⟨_,mc,h.point⟩
    exact invalid.not_site q (q.tree.cover.member mb w.tip.mark)
  exact (survey_no_turn p q hd ds pq qp survey ma mc e h la (by
    have lim := survey_rail p qp hd mc h pc near (e.tipShot ma) e.pos
    have hi : long c.scale < 61/100*c.scale := by unfold long;nlinarith [r_hi,c.pos]
    linarith [e.low.1]) near) rfl

theorem linear_axis (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D) (ds : 256*D≤S)
    (pq : Near P Q D) (_qp : Near Q P D) (survey : Survey Q P D S)
    (ma : a ∈ P) (mb : b ∈ Q) (v : Frame a x d f g k) (w : Frame b y d f g m)
    (base : dist x y ≤ 8*D) (big : 320*S < b.scale) (cost : |a.scale-b.scale| ≤ 34*D)
    (axis : go x d (a.scale/2) ∈ a.sites) : go y d (b.scale/2) ∈ b.sites := by
  rcases w.kind with ⟨_,tip⟩|⟨_,j⟩
  · exact tip
  obtain ⟨_,_,_,_,beyond⟩ := j.frame
  obtain ⟨z,close,c,mc,large,n0,alt⟩ := survey_fit q p hd ds pq survey mb beyond big
  have hc := alt.elim (·.point) (·.point)
  obtain ⟨_,_,_,_,u⟩ := hc.frame
  have lim : b.scale/4 ≤ long c.scale+17*D := by
    rcases alt with u'|u'
    · exact le_trans (by linarith [half_lt b.pos]) (survey_rail q pq hd mc u' large close (beyond.railShot mb) (long_pos b.pos))
    exact le_trans beyond.low.1 (survey_rail q pq hd mc u' large close (beyond.tipShot mb) beyond.pos)
  have cap : long c.scale < 61/100*c.scale := by unfold long;nlinarith [r_hi,c.pos]
  have neq : z ≠ go x d (a.scale/2) := by
    intro eq
    exact (show Hub P z from ⟨_,mc,hc⟩).not_site p (eq.symm ▸ p.tree.cover.member ma axis)
  have sep := node_bound p mc u (v.axisShot ma).flip.vertex neq
  have price := abs_le.mp cost
  have far : dist (go x d (a.scale/2)) (go y d (b.scale/2)) ≤ 25*D := by
    have d1 := go_gap x v.geom.nd (a.scale/2) (b.scale/2)
    have est : |a.scale/2-b.scale/2| ≤ 17*D := by rw [abs_le];constructor <;> linarith
    linarith [shift_dist x y d (b.scale/2),dist_triangle (go x d (a.scale/2)) (go x d (b.scale/2)) (go y d (b.scale/2))]
  linarith [dist_comm z (go x d (a.scale/2)),dist_triangle (go x d (a.scale/2)) (go y d (b.scale/2)) z]

theorem survey_frame (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 256*D≤S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Survey P Q D S) (back : Survey Q P D S)
    (ma : a ∈ P) (v : Frame a x d f g k) (big : 321*S < a.scale) :
    ∃ y, dist x y ≤ 8*D ∧ ∃ b ∈ Q, ∃ m, Frame b y d f g m ∧ |a.scale-b.scale| ≤ 34*D ∧
      |k-m| ≤ 17*D ∧ (go x d (a.scale/2) ∈ a.sites ↔ go y d (b.scale/2) ∈ b.sites) := by
  have ga : 320*S < a.scale := by linarith
  obtain ⟨y,base,b,mb,bigB,m,w⟩ := survey_exact p q hd ds pq qp survey ma v ga
  have price := survey_price p q hd pq qp ma mb v w (by linarith) (by linarith) base
  have gb : 320*S < b.scale := by linarith [abs_le.mp price]
  have axis : go x d (a.scale/2) ∈ a.sites ↔ go y d (b.scale/2) ∈ b.sites := by
    exact ⟨linear_axis p q hd ds pq qp back ma mb v w base gb price,
      linear_axis q p hd ds qp pq survey mb ma w v (by rw [dist_comm];exact base) ga
        (by rw [abs_sub_comm];exact price)⟩
  refine ⟨_,base,_,mb,_,w,price,?_,axis⟩
  have estimate := abs_le.mp price
  rw [abs_le]
  rcases v.kind with ⟨u,r⟩|⟨u,r⟩ <;> rcases w.kind with ⟨t0,t1⟩|⟨t0,t1⟩
  · constructor <;> linarith
  · exact (t1.free (axis.mp r)).elim
  · exact (r.free (axis.mpr t1)).elim
  constructor <;> linarith

end Oct.Proximity
#print axioms Oct.Proximity.survey_frame
