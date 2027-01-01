import OctEfficientAdvance
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Oct.Narrow.Efficient
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


variable {n : ℕ}

open Oct.Model Metric

open Oct.Narrow.Width
variable {n : ℝ} {c : Block} {d' f' g' : V}

theorem rod_sample (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 51*D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (ma : a ∈ P)
    (v : Frame a x d f g k) (ma' : 22*S < a.scale) (i : ℝ)
    (low : 49*D < i) (high : 49*D < long a.scale-i)
    (nearY : dist x y ≤ 8*D) (nearZ : dist (go x f (long a.scale)) z ≤ 8*D)
    (farY : ∃ c ∈ Q, 4*S < c.scale ∧ hub c y) (farZ : ∃ c ∈ Q, 4*S < c.scale ∧ hub c z) :
    (∃ a ∈ Q, 64*D < a.scale ∧
      ∃ y d1 l1 k1, hub a (go y d1 l1) ∧ Link a y (go y d1 l1) ∧
      Compass d1 ∧ N d1=1 ∧ 0 < l1 ∧ 0≤k1 ∧ k1≤l1 ∧ dist (go x f i) (go y d1 k1) ≤ D) →
    (∃ j, 0 ≤ j ∧ Shot Q y f j ∧ ∃ u : ℝ, 0≤u ∧ u≤j ∧ dist (go x f i) (go y f u) ≤ D) ∨
    (∃ j, 0 ≤ j ∧ Shot Q z (-f) j ∧ ∃ u : ℝ, 0≤u ∧ u≤j ∧ dist (go x f i) (go z (-f) u) ≤ D) := by
  have h := v.railShot ma
  have fs := v.geom.nf
  rintro ⟨b,mb,size,u,w,e,j,knot,edge,c,nw,pe,o,l',test⟩
  have ray : Shot Q u w e := ⟨_,mb,edge⟩
  have room : 4*D < e-j := by
    by_contra! small
    have hi := dist_triangle (go x f i) (go u w j) (go u w e)
    rw [go_gap u nw,abs_of_nonpos (sub_nonpos.mpr l')] at hi
    exact rod_band p qp hd h fs (long_pos a.pos) mb knot size (k:=i) (h:=5*D) (by linarith) (by linarith) (by linarith)
  have sample := on_rail ray pe o l'
  obtain ⟨r,mr,le⟩ := qp _ sample
  have stay : dist (go x f i) r ≤ 2*D := by linarith [dist_triangle (go x f i) (go u w j) r]
  have member := interior p h fs (long_pos a.pos) (by linarith : 0 ≤ i) (by linarith) mr (by linarith) (by linarith)
  obtain ⟨s0,_,_,rfl⟩ := inside_ray member (long_pos a.pos)
  rw [go_gap x fs] at stay
  have lim := abs_le.mp stay
  have hit := on_rail ray pe (by linarith : 0 ≤ j+4*D) (by linarith)
  rw [← go_add] at hit
  have direction := cross_line p qp hd h fs (long_pos a.pos) c (by rw [dist_comm];exact le)
    (by linarith) (by linarith) hit
  rcases direction with h|h
  · subst w
    have first : Hub Q z := by obtain ⟨_,mc,_,t⟩ := farZ;exact ⟨_,mc,t⟩
    obtain ⟨eq,z',hn⟩ := rod_advance p q hd ds pq qp ma mb v ma' knot size edge pe o l' i test low high first nearZ farZ
    right
    have rev := ray.flip
    rw [eq] at rev
    exact ⟨_,pe.le,rev,_,hn,by linarith,by rw [← z'];exact test⟩
  rw [h] at test ray knot edge
  obtain ⟨_,_,_,e'⟩ := v.beyond
  have reverse : dist (go (go x f (long a.scale)) (-f) (long a.scale-i)) (go u (-f) j) ≤ D := by
    rw [go_rev];exact test
  have first : Hub Q y := by obtain ⟨_,mc,_,t⟩ := farY;exact ⟨_,mc,t⟩
  obtain ⟨eq,z',hn⟩ := rod_advance p q hd ds pq qp ma mb e' ma' knot size edge pe o l'
    (long a.scale-i) reverse high (by linarith) first (by rw [go_back];exact nearY) farY
  left
  have rev := ray.flip
  rw [eq,neg_neg] at rev
  rw [neg_neg] at z'
  exact ⟨_,pe.le,rev,_,hn,by linarith,by rw [← z'];exact test⟩

theorem rod_room (_p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 51*D ≤ S)
    (pq : Near P Q D) (ma : a ∈ P) (mb : b ∈ Q)
    (v : Frame a x d f g k) (u : Frame b y d' g' f m)
    (pa : 22*S < a.scale) (base : dist x y ≤ 8*D)
    (close : dist (go x f (long a.scale)) z ≤ 8*D) (mc : c ∈ Q) (pc : 8*S < c.scale) (joint : hub c z) :
    m + S ≤ long a.scale := by
  obtain ⟨_,_,_,w⟩ := v.beyond
  have left := survey_bar q pq hd (u.tipShot mb) v.geom.nf u.pos ma w.point (by linarith)
    (by rw [dist_comm];exact base) (by linarith [half_lt a.pos])
  have sep : z ≠ go y f m :=
    fun e => (show Hub Q z from ⟨_,mc,joint⟩).not_site q (e.symm ▸ q.tree.cover.member mb u.tip.mark)
  obtain ⟨_,_,_,_,w'⟩ := joint.frame
  have bound := node_bound q mc w' (u.tipShot mb).flip.vertex sep
  by_contra! bad
  have lim : |long a.scale-m| ≤ S := by rw [abs_le];constructor <;> linarith
  have offset : dist (go x f (long a.scale)) (go y f m) ≤ S+8*D := by
    linarith [go_gap x v.geom.nf (long a.scale) m,shift_dist x y f m,
      dist_triangle (go x f (long a.scale)) (go x f m) (go y f m)]

  linarith [dist_triangle z (go x f (long a.scale)) (go y f m),dist_comm z (go x f (long a.scale))]

end Oct.Narrow.Efficient
#print axioms Oct.Narrow.Efficient.rod_sample
#print axioms Oct.Narrow.Efficient.rod_room
