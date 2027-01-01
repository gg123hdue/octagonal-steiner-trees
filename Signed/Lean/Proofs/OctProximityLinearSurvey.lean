import OctProximitySharpLocal
import OctProximityWide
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

theorem survey_cross (p : Layout s A P) (qp : Near Q P D) (hd : 0 < D)
    (ray : Shot P x d l) (nd : N d=1) (hl : 0 < l)
    (mb : b ∈ Q) (w : hub b y) (size : 64*D < b.scale)
    (near : dist (go x d k) y ≤ D) (low : 7*D < k) (high : 7*D < l-k) : False := by
  obtain ⟨u,v,z,k',fr⟩ := w.frame
  have align {i : V} (h : i=u ∨ i=v ∨ i=z) : i=d ∨ i= -d := by
    obtain ⟨wi,_,len,bound,shot⟩ := frame_compass mb fr h
    exact cross_line p qp hd ray nd hl wi near low high
      (on_rail shot (by linarith) (by linarith : 0 ≤ 4*D) (by linarith))
  have r := align (.inl rfl)
  have p' := align (.inr (.inl rfl))
  have ne := fr.geom.df
  have op := fr.geom.gap
  grind


theorem thin_annulus (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (big : 320*S < a.scale) (qp : Near Q P D) (hd : 0 < D) (ds : D≤S)
    (mb : b ∈ Q) (w : hub b y) (size : 64*D < b.scale)
    (far : 8*D < dist x y) (room : dist x y ≤ a.scale/4-9*D) : False := by
  obtain ⟨z,hz,eq⟩ := qp _ (vertex_in (show Hub Q y from ⟨_,mb,w⟩).vertex)
  obtain ⟨i,h,j,hj,rfl⟩ := frame_ray p ma v hz (by linarith [dist_triangle x y z])
  obtain ⟨_,n,l,lo,e⟩ := frame_compass ma v h
  have price := go_dist x n hj
  have up := dist_triangle x (go x i j) y
  rw [dist_comm x (go x i j),price,dist_comm (go x i j) y] at up
  have down := dist_triangle (go x i j) y x
  rw [price,dist_comm (go x i j) y,dist_comm y x] at down
  exact survey_cross p qp hd e n (by linarith) mb w size (by rw [dist_comm];exact eq)
    (by linarith only [up,down,eq,ds,hd,lo,big,room,far])
    (by linarith only [up,down,eq,ds,hd,lo,big,room,far])


def FarTip (P : List Block) (x : Plane) (w : V) (S : ℝ) :=
  ∃ b ∈ P, 77*S < b.scale ∧ ∃ z y, z ∈ b.sites ∧ (z,y) ∈ b.rods ∧
    dist x z ≤ 12/5*S ∧ ∃ e : ℝ, 0 < e ∧ y.pt-z.pt=e • w

theorem probe_terminal (p : Layout s A P) (q : Layout t B Q) (ma : a ∈ P) (v : Frame a x d f g k)
    (large : 320*S < a.scale) (qp : Near Q P D) (hd : 0 < D) (ds : 256*D≤S)
    (survey : Survey P Q D S)
    (no : ¬ ∃ y, dist x y ≤ 8*D ∧ ∃ b ∈ Q, 80*D ≤ b.scale ∧ hub b y)
    (axis : w=d ∨ w=f ∨ w=g) (bad : ¬ (-w=d ∨ -w=f ∨ -w=g)) :
    FarTip Q x w S := by
  obtain ⟨_,hw,len,lower,shot⟩ := frame_compass ma v axis
  obtain ⟨b,mb,size,z,h,l,m,endpt,edge,i,nh,hl,hu,le,n⟩ := survey_edge survey
    (on_rail shot (by linarith) (by linarith : 0 ≤ 11/8*S) (by linarith))
  have budget : dist x (go z h m) ≤ 19/8*S := by
    linarith [dist_triangle x (go x w (11/8*S)) (go z h m),
      go_dist x hw (show 0 ≤ 11/8*S by linarith),dist_comm x (go x w (11/8*S))]
  have reach : 3/8*S ≤ dist x (go z h m) := by
    linarith [dist_triangle x (go z h m) (go x w (11/8*S)),
      go_dist x hw (show 0 ≤ 11/8*S by linarith),dist_comm x (go x w (11/8*S)),
      dist_comm (go z h m) (go x w (11/8*S))]
  have cap : l ≤ b.scale := by
    obtain ⟨_,_,_,_,u⟩ := endpt.frame
    have use : Link b (go z h l) z := Or.symm edge
    have lenB : dist z (go z h l) = l := by rw [dist_comm,go_dist z nh hl.le]
    generalize go z h l = Y at u use lenB
    rcases u.cover _ use with e|e|e
    · rw [e,go_dist _ u.geom.nd (half_pos b.pos).le] at lenB;linarith [b.pos]
    · rw [e,go_dist _ u.geom.nf (long_pos b.pos).le] at lenB
      unfold long at lenB;nlinarith [r_hi,b.pos]
    rw [e,go_dist _ u.geom.ng u.pos.le] at lenB;linarith [u.low.2,b.pos]
  have far : a.scale/4-9*D < dist x (go z h l) := by
    by_contra! low
    have near := le_of_not_gt (fun far => thin_annulus p ma v large qp hd (by linarith)
      mb endpt size far low)
    have tr := dist_triangle x (go z h l) (go z h m)
    rw [go_gap z nh,abs_of_nonneg (by linarith)] at tr
    exact no ⟨_,near,_,mb,by linarith,endpt⟩
  have tr := dist_triangle x (go z h m) (go z h l)
  rw [go_gap z nh,abs_of_nonpos (by linarith)] at tr
  have scale : 77*S < b.scale := by linarith
  have room : 11/8*S+4*D < l-m := by linarith
  have none (u : Plane) (hit : hub b u) : 8*D < dist x u :=
    lt_of_not_ge (fun e => no ⟨_,e,_,mb,by linarith,hit⟩)
  have ray0 : Shot Q z h l := ⟨_,mb,edge⟩
  obtain ⟨e,me,eq⟩ := qp _ (on_rail ray0 hl hu le)
  have stay : dist (go x w (11/8*S)) e ≤ S+D := by
    linarith [dist_triangle (go x w (11/8*S)) (go z h m) e]
  have mem := interior p shot hw (by linarith) (by linarith : 0 ≤ 11/8*S) (by linarith)
    me (by linarith) (by linarith)
  obtain ⟨j,j0,j1,rfl⟩ := inside_ray mem (by linarith)
  rw [go_gap x hw] at stay
  have lim := abs_le.mp stay
  have near : dist (go x w j) (go z h m) ≤ D := by rw [dist_comm];exact eq
  have opposed {t0 : Plane} (wi : Compass (-w)) (hit : dist (go x (-w) (4*D)) t0 ≤ 2*D)
      (mt : t0 ∈ ink P) : False := by
    have unit : N (-w)=1 := by rw [N_neg,hw]
    obtain ⟨u,a',e,he,rfl⟩ := frame_ray p ma v mt (by
      linarith [dist_triangle x (go x (-w) (4*D)) t0,dist_comm x (go x (-w) (4*D)),
        go_dist x unit (show 0 ≤ 4*D by linarith)])
    rw [Plane.dist_def] at hit
    simp only [go,add_sub_add_left_eq_sub] at hit
    rcases line_sharp wi (frame_compass ma v a').1 (by linarith : 0 < 4*D)
      (k:=e) (by linarith) with r0|r0
    · exact bad (r0.symm ▸ a')
    rw [r0,smul_neg,show -((4*D) • u)-e • u= -((4*D) • u+e • u) by abel,
      ← add_smul,N_neg,N_smul,abs_of_nonneg (by linarith),(frame_compass ma v a').2.1] at hit
    linarith
  have ray : Shot Q z h l := ⟨_,mb,edge⟩
  have extra := on_rail ray hl (by linarith : 0 ≤ m+4*D) (by linarith)
  rw [← go_add] at extra
  rcases cross_line p qp hd shot hw (by linarith) i near (by linarith) (by linarith) extra with orientation|orientation
  · subst h
    have bound : m < (j+4*D) := by
      by_contra! enough
      have test := on_rail ray hl (by linarith : 0 ≤ m+ -((j+4*D))) (by linarith)
      obtain ⟨t,ht,distT⟩ := qp _ test
      have matchPoint : dist (go x (-w) (4*D)) t ≤ 2*D := by
        have shift := nearby_advance x z w (j) m (-((j+4*D)))
        rw [show j + -((j+4*D)) = -(4*D) by ring,show go x w (-(4*D)) = go x (-w) (4*D) by simp [go]] at shift
        linarith [dist_triangle (go x (-w) (4*D)) (go z w (m + -((j+4*D)))) t]
      exact opposed (compass_reverse ray nh hl) matchPoint ht
    have zz : dist x z ≤ 12/5*S := by
      have nearZ := nearby_advance x z w j m (-m)
      rw [add_neg_cancel,show go z w 0=z by simp [go]] at nearZ
      have val := dist_triangle x (go x w (j+ -m)) z
      have gap := go_gap x nh (j+ -m) 0
      rw [show go x w 0=x by simp [go],sub_zero] at gap
      rw [dist_comm x (go x w (j+ -m)),gap] at val
      have small : |j+ -m| ≤ 19/8*S+2*D := by rw [abs_le];constructor <;> linarith
      linarith
    obtain ⟨m1,m2,_⟩ := (edges_at edge).resolve_left (fun j' => by
      exact thin_annulus p ma v large qp hd (by linarith) mb j' size (none z j') (by linarith))
    exact ⟨_,mb,scale,z,_,m1,m2,by linarith,l,hl,go_sub ..⟩
  have test := on_rail ray hl (by linarith : 0 ≤ m+(j+4*D)) (by linarith)
  obtain ⟨t,ht,distT⟩ := qp _ test
  have matchPoint : dist (go x (-w) (4*D)) t ≤ 2*D := by
    rw [← orientation]
    rw [show w= -h by rw [orientation,neg_neg]] at near
    rw [show go x (-h) j = go x h (-j) by simp [go]] at near
    have shift := nearby_advance x z h (-j) m (j+4*D)
    rw [show -j+(j+4*D)=4*D by ring] at shift
    exact (dist_triangle (go x h (4*D)) (go z h (m+(j+4*D))) t).trans
      ((add_le_add (shift.trans_le near) distT).trans (by linarith))
  exact (opposed (compass_reverse shot hw (by linarith)) matchPoint ht).elim

theorem two_far (q : Layout t B Q)
    (f1 : FarTip Q x f D) (f2 : FarTip Q x g D) (off : dot f g = 0) (nf : N f=1)
    (ng : N g=1) (ne : f ≠ g) : False := by
  obtain ⟨b,mb,lb,z,y,zs,mem,p,i,hi,eq⟩ := f1
  obtain ⟨c,mc,lc,z',y',zs',mem',p',j,hj,eq'⟩ := f2
  have bound : dist z z' ≤ 24/5*D := by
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

theorem survey_hub (p : Layout s A P) (q : Layout t B Q) (ma : a ∈ P)
    (v : Frame a x d f g k) (large : 320*S < a.scale)
    (survey : Survey P Q D S) (qp : Near Q P D) (hd : 0 < D) (ds : 256*D≤S) : ∃ y, dist x y ≤ 8*D ∧ ∃ b ∈ Q, 80*D ≤ b.scale ∧ hub b y := by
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
  exact two_far q
    (probe_terminal p q ma v large qp hd ds survey bad (.inr (.inl rfl)) fa)
    (probe_terminal p q ma v large qp hd ds survey bad (.inr (.inr rfl)) ga)
    v.geom.ortho v.geom.nf v.geom.ng v.geom.fg

end Oct.Proximity
#print axioms Oct.Proximity.survey_hub
