import OctEfficientHub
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
variable {d' f' g' : V}

theorem rod_fit (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 51*D≤S)
    (qp : Near Q P D) (survey : Sampling P Q D S) (ma : a ∈ P)
    (v : Frame a x d f g k) (la : 22*S < a.scale) :
    ∃ y, dist x y ≤ 8*D ∧ ∃ b ∈ Q, 80*D ≤ b.scale ∧ ∃ m, Frame b y d f g m ∨ Frame b y d g f m := by
  obtain ⟨y,base,b,mb,pb,e⟩ := rod_hub p q ma v la survey qp hd ds
  obtain ⟨d',f',g',m,u⟩ := e.frame
  obtain ⟨rfl,r⟩ := u.geom.align v.geom
    (fun _ => local_axis p hd qp mb ma u v (by rw [dist_comm];exact base) pb (by linarith))
  refine ⟨_,base,_,mb,pb,m,?_⟩
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl u
  exact .inr u
variable {n : ℝ} {c : Block}

theorem rod_band {h : ℝ} (p : Layout s A P) (qp : Near Q P D) (hd : 0 < D)
    (ray : Shot P x d l) (nd : N d=1) (hl : 0 < l)
    (mb : b ∈ Q) (w : hub b y) (size : 64*D < b.scale)
    (near : dist (go x d k) y ≤ h) (low : h+9*D < k) (high : h+9*D < l-k) : False := by
  have nn : 0 ≤ h := dist_nonneg.trans near
  obtain ⟨z,mz,hz⟩ := qp _ (vertex_in (show Hub Q y from ⟨_,mb,w⟩).vertex)
  have close : dist (go x d k) z ≤ h+D := by linarith [dist_triangle (go x d k) y z]
  have member := interior p ray nd hl (by linarith : 0≤k) (by linarith) mz (by linarith) (by linarith)
  obtain ⟨j,_,_,rfl⟩ := inside_ray member hl
  have vals := abs_le.mp (show |k-j| ≤ h+D by rw [← go_gap x nd];exact close)
  exact strip_cross p qp hd ray nd hl mb w (by linarith) (by rw [dist_comm];exact hz) (by linarith) (by linarith)

theorem rod_advance (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : 51*D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D)
    (ma : a ∈ P) (mb : b ∈ Q)
    (v : Frame a x d f g k) (ma' : 22*S < a.scale)
    (u : hub b (go z f n)) (mb' : 64*D < b.scale) (edge : Link b z (go z f n))
    (pos : 0<n) (hu : 0≤m) (le : m≤n) (i : ℝ)
    (base : dist (go x f i) (go z f m) ≤ D)
    (low : 49*D < i) (high : 49*D < long a.scale-i)
    (_yy : Hub Q y) (near : dist (go x f (long a.scale)) y ≤ 8*D)
    (farV : ∃ c ∈ Q, 4*S < c.scale ∧ hub c y) :
    go z f n=y ∧ go z f m=go y (-f) (n-m) ∧ 0≤n-m := by
  have hn := v.geom.nf
  have u1 : 0 ≤ n-m := sub_nonneg.mpr le
  have cap : dist (go x f (i+(n-m))) (go z f n) ≤ D := by
    have val := nearby_advance x z f i m (n-m)
    rw [add_sub_cancel] at val;exact val.trans_le base
  have lower : long a.scale ≤ i+(n-m)+10*D := by
    by_contra! bad
    exact rod_band p qp hd (v.railShot ma) hn (long_pos a.pos) mb u mb' cap (by linarith) (by linarith)
  have upper : i+(n-m) ≤ long a.scale+10*D := by
    by_contra! bad
    have val := nearby_advance x z f i m (long a.scale-i)
    rw [add_sub_cancel] at val
    obtain ⟨_,_,mi,mv⟩ := v.beyond
    exact rod_band q pq hd (show Shot Q z f n from ⟨_,mb,edge⟩) hn pos ma mv.point ((by linarith))
      (k:=m+(long a.scale-i)) (h:=D) (by rw [dist_comm,val];exact base) (by linarith) (by linarith)
  have diff : |long a.scale-(i+(n-m))| ≤ 10*D := by rw [abs_le];constructor <;> linarith
  have close : dist (go x f (long a.scale)) (go z f n) ≤ 11*D := by
    linarith [go_gap x hn (long a.scale) (i+(n-m)),dist_triangle (go x f (long a.scale)) (go x f (i+(n-m))) (go z f n)]
  have same : go z f n=y := by
    obtain ⟨c,mc,big,j⟩ := farV
    obtain ⟨_,_,_,_,w⟩ := j.frame
    by_contra bad
    have min := node_bound q mc w (show Hub Q _ from ⟨_,mb,u⟩).vertex (Ne.symm bad)

    linarith [dist_triangle y (go x f (long a.scale)) (go z f n),dist_comm (go x f (long a.scale)) y]
  exact ⟨same,by rw [← same,go_rev],u1⟩

end Oct.Narrow.Efficient
#print axioms Oct.Narrow.Efficient.rod_advance
