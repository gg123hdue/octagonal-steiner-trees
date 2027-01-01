import OctProximityLinearSurvey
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

variable {D m S : ℝ} {d' f' g' h : V}

theorem local_axis (q : Layout t B Q) (hd : 0<D) (pq : Near P Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (j : Frame a x d f g k) (v : Frame b y d' f' g' m)
    (close : dist x y ≤ 8*D) (fa : 80*D ≤ a.scale) (fb : 128*D ≤ b.scale)
    (axis : h=d ∨ h=f ∨ h=g) : h=d' ∨ h=f' ∨ h=g' := by
  obtain ⟨iw,nw,l,al,shot⟩ := frame_compass ma j axis
  have pos : 0 ≤ 14*D := by linarith
  obtain ⟨z,mz,near⟩ := pq _ (on_rail shot (by linarith) pos (by linarith))
  obtain ⟨w,o,e,ee,rfl⟩ := frame_ray q mb v mz (by
    linarith [dist_triangle y x z,dist_triangle x (go x h (14*D)) z,go_dist x nw pos,
      dist_comm y x,dist_comm x (go x h (14*D)),hd])
  have gap : N ((14*D) • h - e • w) < 2*(14*D)/3 := by
    have add := N_add_le ((go x h (14*D)).pt-(go y w e).pt) (y.pt-x.pt)
    rw [show (go x h (14*D)).pt-(go y w e).pt+(y.pt-x.pt) =
      (14*D) • h - e • w by simp only [go];abel, N_sub_comm y.pt x.pt] at add
    rw [Plane.dist_def] at close near
    linarith only [add,near,close,hd]
  rcases line_sharp iw (frame_compass mb v o).1 (by linarith : 0 < 14*D) gap with e0|e0
  · rw [e0];exact o
  rw [e0,smul_neg,show -((14*D) • w)-e • w= -((14*D) • w + e • w) by abel,
    ← add_smul,N_neg,N_smul,abs_of_nonneg (add_nonneg pos ee),compass_unit (frame_compass mb v o).1] at gap
  linarith


theorem survey_fit (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 256*D≤S)
    (qp : Near Q P D) (survey : Survey P Q D S) (ma : a ∈ P)
    (v : Frame a x d f g k) (la : 320*S < a.scale) :
    ∃ y, dist x y ≤ 8*D ∧ ∃ b ∈ Q, 80*D ≤ b.scale ∧ ∃ m, Frame b y d f g m ∨ Frame b y d g f m := by
  obtain ⟨y,base,b,mb,pb,e⟩ := survey_hub p q ma v la survey qp hd ds
  obtain ⟨d',f',g',m,u⟩ := e.frame
  obtain ⟨rfl,r⟩ := u.geom.align v.geom
    (fun _ => local_axis p hd qp mb ma u v (by rw [dist_comm];exact base) pb (by linarith))
  refine ⟨_,base,_,mb,pb,m,?_⟩
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl u
  exact .inr u
theorem survey_bar (p : Layout s A P) (qp : Near Q P D) (hd : 0<D)
    (m : Shot P x d l) (nd : N d=1) (hl : 0<l)
    (mb : b ∈ Q) (hb : hub b (go y d k)) (size : 80*D ≤ b.scale)
    (base : dist x y ≤ 8*D) (far : 16*D < k) : l ≤ k + 17*D := by
  by_contra! bad
  obtain ⟨z,mz,near⟩ := qp _ (vertex_in (show Hub Q _ from ⟨_,mb,hb⟩).vertex)
  have h : dist (go x d k) z ≤ (8+1)*D := by
    linarith [dist_triangle (go x d k) (go y d k) z,shift_dist x y d k]

  have cap : dist x z < l := by
    linarith [dist_triangle x (go x d k) z,dist_comm x (go x d k),go_dist x nd (show 0 ≤ k by linarith)]
  have endpt : dist z (go x d l) < l := by
    have tr := dist_triangle z (go x d k) (go x d l)
    rw [go_gap x nd,abs_of_nonpos (by linarith)] at tr
    linarith [dist_comm z (go x d k)]
  have mid : z ∈ Plane.chords.join x (go x d l) := by
    obtain ⟨a,ma,e⟩ := m
    obtain ⟨i,mi,key,ends⟩ := e.member ma
    obtain ⟨j,mj,w⟩ := mz
    by_cases same : i=j
    · rw [key,same];exact w
    apply False.elim
    have price := go_dist x nd hl.le
    apply (live p).least.separate mi mj same (z:=z) _ _ (positive mj) (CutImage.along w).le
    all_goals rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> linarith [dist_comm x z,dist_comm z (go x d l),dist_comm (go x d l) x]
  obtain ⟨j,j0,j1,rfl⟩ := inside_ray mid hl
  have val : |k-j| ≤ (8+1)*D := by rw [← go_gap x nd];exact h
  have low : 7*D < j := by linarith [abs_le.mp val]
  have high : 7*D < l-j := by linarith [abs_le.mp val]
  exact cross_hub p qp hd m nd hl mb hb size (by rw [dist_comm];exact near) low high


theorem survey_rail (p : Layout s A P) (qp : Near Q P D) (hd : 0<D)
    (mb : b ∈ Q) (u : Frame b y d f g m) (big : 80*D ≤ b.scale)
    (base : dist x y ≤ 8*D) (i : Shot P x f l) (hl : 0 < l) : l ≤ long b.scale+17*D := by
  obtain ⟨_,_,_,v⟩ := u.beyond
  exact survey_bar p qp hd i u.geom.nf hl mb v.point big base (by linarith [half_lt b.pos])

theorem survey_price (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (ma : a ∈ P) (mb : b ∈ Q)
    (v : Frame a x d f g k) (u : Frame b y d f g m)
    (pa : 80*D ≤ a.scale) (pb : 80*D ≤ b.scale) (base : dist x y ≤ 8*D) :
    |a.scale-b.scale| ≤ 34*D := by
  have left := survey_rail p qp hd mb u pb base (v.railShot ma) (long_pos a.pos)
  have right := survey_rail q pq hd ma v pa (by rw [dist_comm];exact base)
    (u.railShot mb) (long_pos b.pos)
  rw [abs_le]
  have h : 1/2 < (1+r)/4 := by linarith [r_lo]
  unfold long at left right
  constructor
  · by_contra! bad;nlinarith only [bad,right,h,hd]
  by_contra! bad;nlinarith only [bad,left,h,hd]


variable {n : ℝ} {c : Block}

theorem no_band (p : Layout s A P) (qp : Near Q P D) (hd : 0 < D)
    (ray : Shot P x d l) (nd : N d=1) (hl : 0 < l)
    (mb : b ∈ Q) (w : hub b y) (size : 64*D < b.scale)
    (near : dist (go x d k) y ≤ S) (low : 4/3*S < k) (high : 4/3*S < l-k)
    (hs : 256*D ≤ S) : False := by
  obtain ⟨z,mz,hz⟩ := qp _ (vertex_in (show Hub Q y from ⟨_,mb,w⟩).vertex)
  have close : dist (go x d k) z ≤ S+D := by linarith [dist_triangle (go x d k) y z]
  have member := interior p ray nd hl (by linarith : 0≤k) (by linarith) mz (by linarith) (by linarith)
  obtain ⟨j,_,_,rfl⟩ := inside_ray member hl
  have vals := abs_le.mp (show |k-j| ≤ S+D by rw [← go_gap x nd];exact close)
  exact transverse_hub p qp hd ray nd hl mb w size (by rw [dist_comm];exact hz) (by linarith) (by linarith)

theorem follow_coarse (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 256*D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D)
    (ma : a ∈ P) (mb : b ∈ Q)
    (v : Frame a x d f g k) (ma' : 320*S < a.scale)
    (u : hub b (go z f n)) (mb' : 64*D < b.scale) (edge : Link b z (go z f n))
    (pos : 0<n) (hu : 0≤m) (le : m≤n) (i : ℝ)
    (base : dist (go x f i) (go z f m) ≤ S)
    (low : 3*S < i) (high : 3*S < long a.scale-i)
    (_yy : Hub Q y) (near : dist (go x f (long a.scale)) y ≤ 8*D)
    (farV : ∃ c ∈ Q, 16*S < c.scale ∧ hub c y) :
    go z f n=y ∧ go z f m=go y (-f) (n-m) ∧ 0≤n-m := by
  have hn := v.geom.nf
  have u1 : 0 ≤ n-m := sub_nonneg.mpr le
  have cap : dist (go x f (i+(n-m))) (go z f n) ≤ S := by
    have val := nearby_advance x z f i m (n-m)
    rw [add_sub_cancel] at val;exact val.trans_le base
  have lower : long a.scale ≤ i+(n-m)+4/3*S := by
    by_contra! bad
    exact no_band p qp hd (v.railShot ma) hn (long_pos a.pos) mb u mb' cap (by linarith) (by linarith) ds
  have upper : i+(n-m) ≤ long a.scale+4/3*S := by
    by_contra! bad
    have val := nearby_advance x z f i m (long a.scale-i)
    rw [add_sub_cancel] at val
    obtain ⟨_,_,mi,mv⟩ := v.beyond
    exact no_band q pq hd (show Shot Q z f n from ⟨_,mb,edge⟩) hn pos ma mv.point ((by linarith))
      (k:=m+(long a.scale-i)) (by rw [dist_comm,val];exact base) (by linarith) (by linarith) ds
  have diff : |long a.scale-(i+(n-m))| ≤ 4/3*S := by rw [abs_le];constructor <;> linarith
  have close : dist (go x f (long a.scale)) (go z f n) ≤ 7/3*S := by
    linarith [go_gap x hn (long a.scale) (i+(n-m)),dist_triangle (go x f (long a.scale)) (go x f (i+(n-m))) (go z f n)]
  have same : go z f n=y := by
    obtain ⟨c,mc,big,j⟩ := farV
    obtain ⟨_,_,_,_,w⟩ := j.frame
    by_contra bad
    have min := node_bound q mc w (show Hub Q _ from ⟨_,mb,u⟩).vertex (Ne.symm bad)

    linarith [dist_triangle y (go x f (long a.scale)) (go z f n),dist_comm (go x f (long a.scale)) y]
  exact ⟨same,by rw [← same,go_rev],u1⟩

theorem coarse_sample (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 256*D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Survey P Q D S) (ma : a ∈ P)
    (v : Frame a x d f g k) (ma' : 320*S < a.scale) (i : ℝ)
    (low : 3*S < i) (high : 3*S < long a.scale-i)
    (nearY : dist x y ≤ 8*D) (nearZ : dist (go x f (long a.scale)) z ≤ 8*D)
    (farY : ∃ c ∈ Q, 16*S < c.scale ∧ hub c y) (farZ : ∃ c ∈ Q, 16*S < c.scale ∧ hub c z) :
    (∃ j, 0 ≤ j ∧ Shot Q y f j ∧ ∃ u : ℝ, 0≤u ∧ u≤j ∧ dist (go x f i) (go y f u) ≤ S) ∨
    (∃ j, 0 ≤ j ∧ Shot Q z (-f) j ∧ ∃ u : ℝ, 0≤u ∧ u≤j ∧ dist (go x f i) (go z (-f) u) ≤ S) := by
  have h := v.railShot ma
  have fs := v.geom.nf
  obtain ⟨b,mb,size,u,w,e,j,knot,edge,c,nw,pe,o,l',test⟩ := survey_edge survey
    (on_rail h (long_pos a.pos) (by linarith : 0 ≤ i) (by linarith))
  have ray : Shot Q u w e := ⟨_,mb,edge⟩
  have room : 16*D < e-j := by
    by_contra! small
    have hi := dist_triangle (go x f i) (go u w j) (go u w e)
    rw [go_gap u nw,abs_of_nonpos (sub_nonpos.mpr l')] at hi
    exact no_band p qp hd h fs (long_pos a.pos) mb knot size (k:=i) (S:=6/5*S) (by linarith) (by linarith) (by linarith) (by linarith)
  have sample := on_rail ray pe o l'
  obtain ⟨r,mr,le⟩ := qp _ sample
  have stay : dist (go x f i) r ≤ 2*S := by linarith [dist_triangle (go x f i) (go u w j) r]
  have member := interior p h fs (long_pos a.pos) (by linarith : 0 ≤ i) (by linarith) mr (by linarith) (by linarith)
  obtain ⟨s0,_,_,rfl⟩ := inside_ray member (long_pos a.pos)
  rw [go_gap x fs] at stay
  have lim := abs_le.mp stay
  have hit := on_rail ray pe (by linarith : 0 ≤ j+16*D) (by linarith)
  rw [← go_add] at hit
  have direction := transverse p qp hd h fs (long_pos a.pos) c (by rw [dist_comm];exact le)
    (by linarith) (by linarith) hit
  rcases direction with h|h
  · subst w
    have first : Hub Q z := by obtain ⟨_,mc,_,t⟩ := farZ;exact ⟨_,mc,t⟩
    obtain ⟨eq,z',hn⟩ := follow_coarse p q hd ds pq qp ma mb v ma' knot size edge pe o l' i test low high first nearZ farZ
    right
    have rev := ray.flip
    rw [eq] at rev
    exact ⟨_,pe.le,rev,_,hn,by linarith,by rw [← z'];exact test⟩
  rw [h] at test ray knot edge
  obtain ⟨_,_,_,e'⟩ := v.beyond
  have reverse : dist (go (go x f (long a.scale)) (-f) (long a.scale-i)) (go u (-f) j) ≤ S := by
    rw [go_rev];exact test
  have first : Hub Q y := by obtain ⟨_,mc,_,t⟩ := farY;exact ⟨_,mc,t⟩
  obtain ⟨eq,z',hn⟩ := follow_coarse p q hd ds pq qp ma mb e' ma' knot size edge pe o l'
    (long a.scale-i) reverse high (by linarith) first (by rw [go_back];exact nearY) farY
  left
  have rev := ray.flip
  rw [eq,neg_neg] at rev
  rw [neg_neg] at z'
  exact ⟨_,pe.le,rev,_,hn,by linarith,by rw [← z'];exact test⟩

theorem survey_room (_p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 256*D ≤ S)
    (pq : Near P Q D) (ma : a ∈ P) (mb : b ∈ Q)
    (v : Frame a x d f g k) (u : Frame b y d' g' f m)
    (pa : 320*S < a.scale) (base : dist x y ≤ 8*D)
    (close : dist (go x f (long a.scale)) z ≤ 8*D) (mc : c ∈ Q) (pc : 128*S < c.scale) (joint : hub c z) :
    m + 4*S ≤ long a.scale := by
  obtain ⟨_,_,_,w⟩ := v.beyond
  have left := survey_bar q pq hd (u.tipShot mb) v.geom.nf u.pos ma w.point (by linarith)
    (by rw [dist_comm];exact base) (by linarith [half_lt a.pos])
  have sep : z ≠ go y f m :=
    fun e => (show Hub Q z from ⟨_,mc,joint⟩).not_site q (e.symm ▸ q.tree.cover.member mb u.tip.mark)
  obtain ⟨_,_,_,_,w'⟩ := joint.frame
  have bound := node_bound q mc w' (u.tipShot mb).flip.vertex sep
  by_contra! bad
  have lim : |long a.scale-m| ≤ 4*S := by rw [abs_le];constructor <;> linarith
  have offset : dist (go x f (long a.scale)) (go y f m) ≤ 4*S+8*D := by
    linarith [go_gap x v.geom.nf (long a.scale) m,shift_dist x y f m,
      dist_triangle (go x f (long a.scale)) (go x f m) (go y f m)]

  linarith [dist_triangle z (go x f (long a.scale)) (go y f m),dist_comm z (go x f (long a.scale))]

theorem survey_gap (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 256*D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Survey P Q D S)
    (ma : a ∈ P) (mb : b ∈ Q) (mc : c ∈ Q)
    (v : Frame a x d f g k) (u : Frame b y d g f m) (w : Frame c z d' g' (-f) n)
    (pa : 320*S < a.scale) (pb : 128*S < b.scale) (pc : 128*S < c.scale)
    (base : dist x y ≤ 8*D) (close : dist (go x f (long a.scale)) z ≤ 8*D) :
    dist (go y f m) (go z (-f) n) ≤ 7*S ∧ m+n ≤ long a.scale+16*D := by
  have hs : 0 < S := by linarith
  have e := survey_room p q hd ds pq ma mb v u pa base close mc pc w.point
  obtain ⟨_,_,_,v'⟩ := v.beyond
  have e' := survey_room p q hd ds pq ma mc v' w pa close (by rw [go_back];exact base) mb pb u.point
  have hs' := u.low.1
  have ht' := w.low.1
  have offset : dist (go y f (long a.scale-n)) (go z (-f) n) ≤ 16*D := by
    have pr := shift_dist (go x f (long a.scale)) z (-f) n
    have eq : go (go x f (long a.scale)) (-f) n = go x f (long a.scale-n) := by
      simpa using go_rev x f (long a.scale) (long a.scale-n)
    rw [eq] at pr
    linarith [shift_dist y x f (long a.scale-n),dist_comm x y,
      dist_triangle (go y f (long a.scale-n)) (go x f (long a.scale-n)) (go z (-f) n)]
  have upper : m+n ≤ long a.scale+16*D := by
    by_contra! bad
    exact no_inner_node q (u.tipShot mb) v.geom.nf u.pos (by linarith : 0 ≤ long a.scale-n)
      (by linarith) (w.tipShot mc).flip.vertex (by linarith) (by linarith)
  have low : long a.scale ≤ m+n+6*S := by
    rcases coarse_sample p q hd ds pq qp survey ma v pa (m+4*S) (by linarith) (by linarith)
      base close ⟨_,mb,by linarith,u.point⟩ ⟨_,mc,by linarith,w.point⟩ with
      ⟨j,hj,stick,o,co,oc,near⟩ | ⟨j,hj,stick,o,co,oc,near⟩
    · have len := stick.clip q v.geom.nf u.pos (u.tipShot mb).flip.vertex
      have bound := dist_triangle (go x f (m+4*S)) (go y f o) (go x f o)
      rw [go_gap x v.geom.nf,dist_comm (go y f o),shift_dist] at bound
      linarith [abs_le.mp (bound.trans (by linarith : dist (go x f (m+4*S)) (go y f o)+dist x y ≤ S+8*D))]
    have len := stick.clip q w.geom.ng w.pos (w.tipShot mc).flip.vertex
    have tri := dist_triangle (go x f (m+4*S)) (go z (-f) o) (go x f (long a.scale))
    have length := dist_triangle (go z (-f) o) z (go x f (long a.scale))
    rw [go_dist _ w.geom.ng co,dist_comm z] at length
    rw [go_gap x v.geom.nf,abs_of_nonpos (by linarith)] at tri
    linarith
  have dif : |m-(long a.scale-n)| ≤ 6*S := by rw [abs_le];constructor <;> linarith
  exact ⟨by linarith [go_gap y v.geom.nf m (long a.scale-n),
    dist_triangle (go y f m) (go y f (long a.scale-n)) (go z (-f) n)],upper⟩

end Oct.Proximity
#print axioms Oct.Proximity.survey_gap
