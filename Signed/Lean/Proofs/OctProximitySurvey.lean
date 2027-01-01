import OctProximityInterior

/-! Isolate substantial hubs in an annulus and detect a junction using
two long ordinary samples selected outside tiny subassemblies. -/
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

variable {S D : ℝ} {w h : V} {m : ℝ}

theorem Near.raise (n : Near P Q D) (e : D≤S) : Near P Q S := by
  intro v hv
  obtain ⟨_,m,l⟩ := n _ hv
  exact ⟨_,m,l.trans e⟩

def Found (P : List Block) (x : Plane) (S : ℝ) :=
  ∃ y, dist x y ≤ 128*S ∧ ∃ b ∈ P, 16384*S < b.scale ∧ hub b y

theorem annulus (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (big : 536870912*S < a.scale) (qp : Near Q P D) (hd : 0 < D) (ds : D≤S)
    (mb : b ∈ Q) (w : hub b y) (size : 64*D < b.scale)
    (far : 128*S < dist x y) (room : dist x y ≤ 8192*(8192*S)) : False := by
  obtain ⟨z,hz,eq⟩ := qp _ (vertex_in (show Hub Q y from ⟨_,mb,w⟩).vertex)
  obtain ⟨i,h,j,hj,rfl⟩ := frame_ray p ma v hz (by linarith [dist_triangle x y z])
  obtain ⟨_,n,l,lo,e⟩ := frame_compass ma v h
  have price := go_dist x n hj
  have up := dist_triangle x (go x i j) y
  rw [dist_comm x (go x i j),price,dist_comm (go x i j) y] at up
  have down := dist_triangle (go x i j) y x
  rw [price,dist_comm (go x i j) y,dist_comm y x] at down
  exact transverse_hub p qp hd e n (by linarith) mb w size (by rw [dist_comm];exact eq)
    (by linarith only [up,down,eq,ds,hd,lo,big,room,far])
    (by linarith only [up,down,eq,ds,hd,lo,big,room,far])

def LongTip (P : List Block) (x : Plane) (w : V) (D : ℝ) :=
  ∃ b ∈ P, 4096*D < b.scale ∧ ∃ z y, z ∈ b.sites ∧ (z,y) ∈ b.rods ∧
    dist x z ≤ 121*D ∧ ∃ e : ℝ, 0 < e ∧ y.pt-z.pt=e • w

theorem wide_tip (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (large : 8192*D < a.scale) (close : Near Q P D) (hd : 0 < D) (none : ∀ y, hub b y → 128*D < dist x y)
    (axis : w=d ∨ w=f ∨ w=g) (bad : ¬ (-w=d ∨ -w=f ∨ -w=g))
    (mb : b ∈ Q) (scale : 4096*D < b.scale) (endpt : hub b (go z h l)) (edge : Link b z (go z h l))
    (i : Compass h) (nh : N h=1) (hl : 0 < l) (hu : 0≤m) (le : m≤l)
    (n : dist (go x w (40*D)) (go z h m) ≤ D) : LongTip Q x w D := by
  have hw := (frame_compass ma v axis).2.1
  have budget : dist x (go z h m) ≤ 41*D := by
    linarith [dist_triangle x (go x w (40*D)) (go z h m),
      go_dist x hw (show 0 ≤ 40*D by linarith),dist_comm x (go x w (40*D))]
  have far : 128*D < dist x (go z h l) :=
    none _ endpt
  have room : 80*D < l-m := by
    have tr := dist_triangle x (go z h m) (go z h l)
    rw [go_gap _ nh,abs_of_nonpos (sub_nonpos.mpr le)] at tr
    linarith
  have ray : Shot Q z h l := ⟨_,mb,edge⟩
  have extra := on_rail ray hl (by linarith : 0 ≤ m+16*D) (by linarith)
  rw [← go_add] at extra
  rcases scan p ma v large close hd axis i nh n extra with orientation|orientation
  · subst h
    have bound : m < 80*D := by
      by_contra! enough
      have test := on_rail ray hl (by linarith : 0 ≤ m+ -(80*D)) (by linarith)
      obtain ⟨t,ht,distT⟩ := close _ test
      have matchPoint : dist (go x (-w) (40*D)) t ≤ 2*D := by
        have j := nearby_advance x z w (40*D) m (-(80*D))
        rw [show 40*D + -(80*D) = -(40*D) by ring,show go x w (-(40*D)) = go x (-w) (40*D) by simp [go]] at j
        linarith [dist_triangle (go x (-w) (40*D)) (go z w (m + -(80*D))) t]
      have base : dist x t < a.scale/4 := by
        have hit := go_dist x (show N (-w)=1 by rw [N_neg,nh]) (show 0 ≤ 40*D by linarith)
        linarith [dist_triangle x (go x (-w) (40*D)) t,dist_comm x (go x (-w) (40*D))]
      obtain ⟨u,a',q,hq,rfl⟩ := frame_ray p ma v ht base
      have e := compass_test (compass_reverse ray nh hl) (frame_compass ma v a').1
        (by linarith : 0 ≤ 40*D) hq (by linarith : 0 ≤ 2*D) matchPoint
        (by rw [dist_self];linarith) (by linarith)
      exact bad (e.symm ▸ a')
    have zz : dist x z ≤ 121*D := by
      linarith [dist_triangle x (go z w m) z,go_dist z nh hu]
    obtain ⟨m1,m2,_⟩ := (edges_at edge).resolve_left (fun q => (none _ q).not_ge (by linarith))
    exact ⟨_,mb,scale,z,_,m1,m2,by linarith,l,hl,go_sub ..⟩
  have test := on_rail ray hl (by linarith : 0 ≤ m+80*D) (by linarith)
  obtain ⟨t,ht,distT⟩ := close _ test
  have matchPoint : dist (go x (-w) (40*D)) t ≤ 2*D := by
    rw [orientation,neg_neg]
    rw [orientation] at n
    have j := nearby_advance x z h (-(40*D)) m (80*D)
    rw [show -(40*D)+80*D=40*D by ring,show go x h (-(40*D))=go x (-h) (40*D) by simp [go]] at j
    linarith [dist_triangle (go x h (40*D)) (go z h (m+80*D)) t]
  have low := go_dist x (show N (-w)=1 by rw [N_neg,hw]) (show 0 ≤ 40*D by linarith)
  obtain ⟨u,a',q,hq,rfl⟩ := frame_ray p ma v ht (by
    linarith [dist_triangle x (go x (-w) (40*D)) t,dist_comm x (go x (-w) (40*D))])
  obtain ⟨_,pm,rs⟩ := (frame_compass ma v axis).2.2
  have e := compass_test (compass_reverse rs hw (by linarith [a.pos]))
    (frame_compass ma v a').1 (by linarith : 0 ≤ 40*D) hq (by linarith : 0 ≤ 2*D) matchPoint
    (by rw [dist_self];linarith) (by linarith)
  exact (bad (e.symm ▸ a')).elim

theorem two_wide (q : Layout t B Q)
    (f1 : LongTip Q x f D) (f2 : LongTip Q x g D) (off : dot f g = 0) (nf : N f=1)
    (ng : N g=1) (ne : f ≠ g) : False := by
  obtain ⟨b,mb,lb,z,y,zs,mem,p,i,hi,eq⟩ := f1
  obtain ⟨c,mc,lc,z',y',zs',mem',p',j,hj,eq'⟩ := f2
  have bound : dist z z' ≤ 242*D := by
    linarith [dist_triangle z x z',dist_comm z x]
  by_cases same : b=c
  · subst c
    have fix : z=z' := by
      by_contra bad
      have lo := b.spacing _ zs _ zs' bad
      linarith [lb,dist_nonneg (x:=z) (y:=z')]
    subst z'
    have u := only_tip zs (.inl mem) (.inl mem')
    exact ne (go_unique nf ng hi hj ((go_eq eq).symm.trans (u.trans (go_eq eq')))).1
  have orth : dot (y.pt-z.pt) (y'.pt-z'.pt) = 0 := by
    rw [eq,eq']
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at off ⊢
    linear_combination (i*j)*off
  have bad := near_perp q.incidence mb mc same zs zs' mem mem' orth
  rcases min_choice b.scale c.scale with u|u <;> rw [u] at bad <;>
    linarith [lb,lc,dist_nonneg (x:=z) (y:=z')]

theorem detect_wide (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (big : 536870912*S < a.scale) (qp : Near Q P D) (hd : 0 < D) (ds : D≤S)
    (survey : Survey P Q D S) (no : ¬ Found Q x S)
    (axis : w=d ∨ w=f ∨ w=g) (bad : ¬ (-w=d ∨ -w=f ∨ -w=g)) :
    LongTip Q x w (8192*S) := by
  obtain ⟨_,nw,len,h,m⟩ := frame_compass ma v axis
  obtain ⟨c,mc,spec,z,f',l,t,j,edge,dir,unit,hl,hu,tl,n⟩ := survey_edge survey
    (on_rail m (by linarith) (by linarith : 0 ≤ 40*(8192*S)) (by linarith))
  have zz : dist x (go z f' t) ≤ 327681*S := by
    linarith [dist_triangle x (go x w (40*(8192*S))) (go z f' t),
      go_dist x nw (show 0 ≤ 40*(8192*S) by linarith),dist_comm x (go x w (40*(8192*S)))]
  have cap : l ≤ c.scale := by
    obtain ⟨_,_,_,_,s0⟩ := j.frame
    have ee : Link c (go z f' l) z := Or.symm edge
    have price : dist z (go z f' l) = l := by rw [dist_comm,go_dist _ unit hl.le]
    generalize ey : go z f' l = Y at s0 ee price
    rw [← price]
    rcases s0.cover _ ee with e1|e1|e1
    · rw [e1,go_dist _ s0.geom.nd (half_pos c.pos).le];linarith [c.pos]
    · rw [e1,go_dist _ s0.geom.nf (long_pos c.pos).le];unfold long;nlinarith [r_hi,c.pos]
    rw [e1,go_dist _ s0.geom.ng s0.pos.le];linarith [s0.low.2,c.pos]
  have reach : 327679*S ≤ dist x (go z f' t) := by
    have tr := dist_triangle x (go z f' t) (go x w (40*(8192*S)))
    rw [dist_comm (go z f' t) (go x w (40*(8192*S))),dist_comm x (go x w (40*(8192*S))),
      go_dist x nw (show 0 ≤ 40*(8192*S) by linarith)] at tr
    linarith
  have far : 8192*(8192*S) < dist x (go z f' l) := by
    by_contra! low
    have zz' : dist x (go z f' l) ≤ 128*S := le_of_not_gt (fun far => annulus p ma v big qp hd ds mc j spec far low)
    have val := dist_triangle x (go z f' l) (go z f' t)
    rw [go_gap z unit,abs_of_nonneg (sub_nonneg.mpr tl)] at val
    exact no ⟨_,zz',_,mc,by linarith,j⟩
  have largeC : 4096*(8192*S) < c.scale := by
    have tr := dist_triangle x (go z f' t) (go z f' l)
    rw [go_gap z unit,abs_of_nonpos (sub_nonpos.mpr tl)] at tr
    linarith
  have avoid (y : Plane) (hit : hub c y) : 128*(8192*S) < dist x y := by
    by_contra! small
    have near : dist x y ≤ 128*S := le_of_not_gt (fun far => annulus p ma v big qp hd ds mc hit spec far (by linarith))
    exact no ⟨_,near,_,mc,by linarith,hit⟩
  exact wide_tip p ma v (by linarith) (Near.raise qp (by linarith)) (by linarith)
    (fun _ c => by linarith [avoid _ c]) axis bad mc largeC j edge dir unit hl hu tl (by linarith)

theorem find_wide (p : Layout s A P) (q : Layout t B Q) (ma : a ∈ P)
    (v : Frame a x d f g k) (large : 536870912*S < a.scale)
    (survey : Survey P Q D S) (qp : Near Q P D) (hd : 0 < D) (ds : D≤S) : Found Q x S := by
  by_contra bad
  have side : f ≠ -g := by
    intro e
    have r := v.geom.ortho
    rw [e,show dot (-g) g = -dot g g by simp [dot];ring] at r
    have u : g ≠ 0 := fun z => by have w := v.geom.ng;rw [z,N_zero] at w;linarith
    have o : dot g g = 0 := by linarith
    have z : g = 0 := by
      simp only [dot] at o
      apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
        nlinarith only [o,sq_nonneg g.1,sq_nonneg g.2]
    contradiction
  have fa : ¬ (-f=d ∨ -f=f ∨ -f=g) := by
    have neq : -f ≠ f := by
      intro e
      have q : f=0 := by
        simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg] at e
        ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith
      have u := v.geom.nf;rw [q,N_zero] at u;linarith
    exact fun e => e.elim (Ne.symm v.geom.gap) (fun m => m.elim neq (fun r => side (by rw [← r,neg_neg])))
  have ga : ¬ (-g=d ∨ -g=f ∨ -g=g) := by
    have neq : -g ≠ g := by
      intro e
      have q : g=0 := by
        simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg] at e
        ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith
      have u := v.geom.ng;rw [q,N_zero] at u;linarith
    exact fun e => e.elim (Ne.symm v.geom.gap') (fun m => m.elim (Ne.symm side) neq)
  exact two_wide q
    (detect_wide p ma v large qp hd ds survey bad (.inr (.inl rfl)) fa)
    (detect_wide p ma v large qp hd ds survey bad (.inr (.inr rfl)) ga)
    v.geom.ortho v.geom.nf v.geom.ng v.geom.fg

end Oct.Proximity
#print axioms Oct.Proximity.find_wide
