import OctProximityCost

/-! A coarse sample in the middle of an internal edge lies on a rod
based at a specified matched endpoint, even if the image has tiny blocks. -/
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

variable {D S m : ℝ} {h : V} {n : ℝ}

theorem go_rev (x : Plane) (f : V) (l i : ℝ) :
    go (go x f l) (-f) (l-i) = go x f i := by
  apply Plane.ext;simp only [go,smul_neg,sub_smul];abel

theorem follow_hub (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D)
    (ma : a ∈ P) (mb : b ∈ Q)
    (v : Frame a x d f g k) (ma' : Medium a S)
    (u : hub b (go z f n)) (mb' : 64*D < b.scale) (edge : Link b z (go z f n))
    (pos : 0<n) (hu : 0≤m) (le : m≤n) (i : ℝ)
    (base : dist (go x f i) (go z f m) ≤ S)
    (low : 256*S < i) (high : 256*S < long a.scale-i)
    (_yy : Hub Q y) (near : dist (go x f (long a.scale)) y ≤ 128*S)
    (farV : ∃ c ∈ Q, Medium c S ∧ hub c y) :
    go z f n=y ∧ go z f m=go y (-f) (n-m) ∧ 0≤n-m := by
  have hn := v.geom.nf
  have hs := hd.trans_le ds
  have u1 : 0 ≤ n-m := sub_nonneg.mpr le
  have cap : dist (go x f (i+(n-m))) (go z f n) ≤ S := by
    have val := nearby_advance x z f i m (n-m)
    rw [add_sub_cancel] at val;exact val.trans_le base
  have lower : long a.scale ≤ i+(n-m)+160*S := by
    by_contra! bad
    exact no_middle p qp hd (v.railShot ma) hn (long_pos a.pos) mb u mb' (by linarith) (by linarith) (by linarith) ds
  have upper : i+(n-m) ≤ long a.scale+160*S := by
    by_contra! bad
    have val := nearby_advance x z f i m (long a.scale-i)
    rw [add_sub_cancel] at val
    obtain ⟨_,_,mi,mv⟩ := v.beyond
    exact no_middle q pq hd (show Shot Q z f n from ⟨_,mb,edge⟩) hn pos ma mv.point (ma'.sample hd ds)
      (k:=m+(long a.scale-i)) (by rw [dist_comm,val];linarith) (by linarith) (by linarith) ds
  have diff : |long a.scale-(i+(n-m))| ≤ 160*S := by rw [abs_le];constructor <;> linarith
  have close : dist (go x f (long a.scale)) (go z f n) ≤ 161*S := by
    linarith [go_gap x hn (long a.scale) (i+(n-m)),dist_triangle (go x f (long a.scale)) (go x f (i+(n-m))) (go z f n)]
  have same : go z f n=y := by
    obtain ⟨c,mc,big,j⟩ := farV
    obtain ⟨_,_,_,_,w⟩ := j.frame
    by_contra bad
    have min := node_bound q mc w (show Hub Q _ from ⟨_,mb,u⟩).vertex (Ne.symm bad)
    unfold Medium at big
    linarith [dist_triangle y (go x f (long a.scale)) (go z f n),dist_comm (go x f (long a.scale)) y]
  exact ⟨same,by rw [← same,go_rev],u1⟩

theorem middle_sample (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Survey P Q D S) (ma : a ∈ P)
    (v : Frame a x d f g k) (ma' : Medium a S) (i : ℝ)
    (low : 256*S < i) (high : 256*S < long a.scale-i)
    (nearY : dist x y ≤ 128*S) (nearZ : dist (go x f (long a.scale)) z ≤ 128*S)
    (farY : ∃ c ∈ Q, Medium c S ∧ hub c y) (farZ : ∃ c ∈ Q, Medium c S ∧ hub c z) :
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
    exact no_middle p qp hd h fs (long_pos a.pos) mb knot size (by linarith) (by linarith) (by linarith) ds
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
    obtain ⟨eq,z',hn⟩ := follow_hub p q hd ds pq qp ma mb v ma' knot size edge pe o l' i test low high first nearZ farZ
    right
    have rev := ray.flip
    rw [eq] at rev
    exact ⟨_,pe.le,rev,_,hn,by linarith,by rw [← z'];exact test⟩
  rw [h] at test ray knot edge
  obtain ⟨_,_,_,e'⟩ := v.beyond
  have reverse : dist (go (go x f (long a.scale)) (-f) (long a.scale-i)) (go u (-f) j) ≤ S := by
    rw [go_rev];exact test
  have first : Hub Q y := by obtain ⟨_,mc,_,t⟩ := farY;exact ⟨_,mc,t⟩
  obtain ⟨eq,z',hn⟩ := follow_hub p q hd ds pq qp ma mb e' ma' knot size edge pe o l'
    (long a.scale-i) reverse high (by linarith) first (by rw [go_back];exact nearY) farY
  left
  have rev := ray.flip
  rw [eq,neg_neg] at rev
  rw [neg_neg] at z'
  exact ⟨_,pe.le,rev,_,hn,by linarith,by rw [← z'];exact test⟩

end Oct.Proximity
#print axioms Oct.Proximity.middle_sample
