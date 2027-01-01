import OctEfficientFollow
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

theorem rod_gap (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 51*D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Sampling P Q D S)
    (ma : a ∈ P) (mb : b ∈ Q) (mc : c ∈ Q)
    (v : Frame a x d f g k) (u : Frame b y d g f m) (w : Frame c z d' g' (-f) n)
    (pa : 22*S < a.scale) (pb : 8*S < b.scale) (pc : 8*S < c.scale)
    (base : dist x y ≤ 8*D) (close : dist (go x f (long a.scale)) z ≤ 8*D) :
    dist (go y f m) (go z (-f) n) ≤ S+24*D ∧ m+n ≤ long a.scale+16*D := by
  have hs : 0 < S := by linarith
  have e := rod_room p q hd ds pq ma mb v u pa base close mc pc w.point
  obtain ⟨_,_,_,v'⟩ := v.beyond
  have e' := rod_room p q hd ds pq ma mc v' w pa close (by rw [go_back];exact base) mb pb u.point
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
  have low : long a.scale ≤ m+n+S+8*D := by
    by_contra! bad0
    obtain ⟨i,left,right,h⟩ := sample survey (v.railShot ma) v.geom.nf (long_pos a.pos)
      (k:=m+50*D) (by linarith) (by linarith)
    rcases rod_sample p q hd ds pq qp ma v pa i (by linarith) (by linarith)
      base close ⟨_,mb,by linarith,u.point⟩ ⟨_,mc,by linarith,w.point⟩ h with
      ⟨j,hj,stick,o,co,oc,near⟩ | ⟨j,hj,stick,o,co,oc,near⟩
    · have len := stick.clip q v.geom.nf u.pos (u.tipShot mb).flip.vertex
      have bound := dist_triangle (go x f i) (go y f o) (go x f o)
      rw [go_gap x v.geom.nf,dist_comm (go y f o),shift_dist] at bound
      linarith [abs_le.mp (bound.trans (by linarith : dist (go x f i) (go y f o)+dist x y ≤ D+8*D))]
    have len := stick.clip q w.geom.ng w.pos (w.tipShot mc).flip.vertex
    have tri := dist_triangle (go x f i) (go z (-f) o) (go x f (long a.scale))
    have length := dist_triangle (go z (-f) o) z (go x f (long a.scale))
    rw [go_dist _ w.geom.ng co,dist_comm z] at length
    rw [go_gap x v.geom.nf,abs_of_nonpos (by linarith)] at tri
    linarith
  have dif : |m-(long a.scale-n)| ≤ S+8*D := by rw [abs_le];constructor <;> linarith
  exact ⟨by linarith [go_gap y v.geom.nf m (long a.scale-n),
    dist_triangle (go y f m) (go y f (long a.scale-n)) (go z (-f) n)],upper⟩


end Oct.Narrow.Efficient
#print axioms Oct.Narrow.Efficient.rod_gap
