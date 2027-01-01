import OctProximitySpan

/-! Matched outside vertices cannot face two terminal rods into one long edge. -/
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

variable {D S m n : ℝ} {d' g' : V} {c : Block}

theorem tip_room (_p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : D ≤ S)
    (pq : Near P Q D) (ma : a ∈ P) (mb : b ∈ Q)
    (v : Frame a x d f g k) (u : Frame b y d' g' f m)
    (pa : Medium a S) (base : dist x y ≤ 128*S)
    (close : dist (go x f (long a.scale)) z ≤ 128*S) (mc : c ∈ Q) (pc : Medium c S) (joint : hub c z) :
    m + 2100*S ≤ long a.scale := by
  obtain ⟨_,_,_,w⟩ := v.beyond
  have left := cost_edge q pq hd ds (u.tipShot mb) v.geom.nf u.pos ma w.point pa
    (by rw [dist_comm];exact base) (by have cap : 16384*S < a.scale := pa;linarith [half_lt a.pos])
  have sep : z ≠ go y f m :=
    fun e => (show Hub Q z from ⟨_,mc,joint⟩).not_site q (e.symm ▸ q.tree.cover.member mb u.tip.mark)
  obtain ⟨_,_,_,_,w'⟩ := joint.frame
  have bound := node_bound q mc w' (u.tipShot mb).flip.vertex sep
  by_contra! bad
  have lim : |long a.scale-m| ≤ 2100*S := by rw [abs_le];constructor <;> linarith
  have offset : dist (go x f (long a.scale)) (go y f m) ≤ 2228*S := by
    linarith [go_gap x v.geom.nf (long a.scale) m,shift_dist x y f m,
      dist_triangle (go x f (long a.scale)) (go x f m) (go y f m)]
  unfold Medium at pc
  linarith [dist_triangle z (go x f (long a.scale)) (go y f m),dist_comm z (go x f (long a.scale))]

theorem gap_sum (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Survey P Q D S)
    (ma : a ∈ P) (mb : b ∈ Q) (mc : c ∈ Q)
    (v : Frame a x d f g k) (u : Frame b y d g f m) (w : Frame c z d' g' (-f) n)
    (pa : Medium a S) (pb : Medium b S) (pc : Medium c S)
    (base : dist x y ≤ 128*S) (close : dist (go x f (long a.scale)) z ≤ 128*S) :
    dist (go y f m) (go z (-f) n) ≤ 716*S ∧ m+n ≤ long a.scale+256*S := by
  have hs := hd.trans_le ds
  have e := tip_room p q hd ds pq ma mb v u pa base close mc pc w.point
  obtain ⟨_,_,_,v'⟩ := v.beyond
  have e' := tip_room p q hd ds pq ma mc v' w pa close (by rw [go_back];exact base) mb pb u.point
  have hs' := pb.tip u hs
  have ht' := pc.tip w hs
  have offset : dist (go y f (long a.scale-n)) (go z (-f) n) ≤ 256*S := by
    have pr := shift_dist (go x f (long a.scale)) z (-f) n
    have eq : go (go x f (long a.scale)) (-f) n = go x f (long a.scale-n) := by
      simpa using go_rev x f (long a.scale) (long a.scale-n)
    rw [eq] at pr
    linarith [shift_dist y x f (long a.scale-n),dist_comm x y,
      dist_triangle (go y f (long a.scale-n)) (go x f (long a.scale-n)) (go z (-f) n)]
  have upper : m+n ≤ long a.scale+256*S := by
    by_contra! bad
    exact no_inner_node q (u.tipShot mb) v.geom.nf u.pos (by linarith : 0 ≤ long a.scale-n)
      (by linarith) (w.tipShot mc).flip.vertex (by linarith) (by linarith)
  have low : long a.scale ≤ m+n+460*S := by
    rcases middle_sample p q hd ds pq qp survey ma v pa (m+300*S) (by linarith) (by linarith)
      base close ⟨_,mb,pb,u.point⟩ ⟨_,mc,pc,w.point⟩ with
      ⟨j,hj,stick,o,co,oc,near⟩ | ⟨j,hj,stick,o,co,oc,near⟩
    · have len := stick.clip q v.geom.nf u.pos (u.tipShot mb).flip.vertex
      have bound := dist_triangle (go x f (m+300*S)) (go y f o) (go x f o)
      rw [go_gap x v.geom.nf,dist_comm (go y f o),shift_dist] at bound
      linarith [abs_le.mp (bound.trans (by linarith : dist (go x f (m+300*S)) (go y f o)+dist x y ≤ 129*S))]
    have len := stick.clip q w.geom.ng w.pos (w.tipShot mc).flip.vertex
    have tri := dist_triangle (go x f (m+300*S)) (go z (-f) o) (go x f (long a.scale))
    have length := dist_triangle (go z (-f) o) z (go x f (long a.scale))
    rw [go_dist _ w.geom.ng co,dist_comm z] at length
    rw [go_gap x v.geom.nf,abs_of_nonpos (by linarith)] at tri
    linarith
  have dif : |m-(long a.scale-n)| ≤ 460*S := by rw [abs_le];constructor <;> linarith
  exact ⟨by linarith [go_gap y v.geom.nf m (long a.scale-n),
    dist_triangle (go y f m) (go y f (long a.scale-n)) (go z (-f) n)],upper⟩

end Oct.Proximity
#print axioms Oct.Proximity.gap_sum
