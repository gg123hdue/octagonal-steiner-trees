import OctProximityLinear

/-! A block close to the deep part of a straight rod is either large,
or no longer than six Hausdorff radii. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Narrow
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


theorem strip_cross (p : Layout s A P) (qp : Near Q P D) (hd : 0 < D)
    (ray : Shot P x d l) (nd : N d=1) (hl : 0 < l)
    (mb : b ∈ Q) (w : hub b y) (size : 16*D < b.scale)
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



theorem foot {a : Block} (hz : z ∈ part a) :
    ∃ y d f g k, Frame a y d f g k ∧ dist z y ≤ 61/100*a.scale := by
  obtain ⟨x,d,f,g,k,v,hit⟩ := part_frame hz
  refine ⟨_,_,_,_,_,v,?_⟩
  rcases hit with m|m|m
  · obtain ⟨i,hi,le,rfl⟩ := inside_ray m (half_pos a.pos)
    rw [go_dist x v.geom.nd hi];linarith [a.pos]
  · obtain ⟨i,hi,le,rfl⟩ := inside_ray m (long_pos a.pos)
    rw [go_dist x v.geom.nf hi]
    unfold long at le;nlinarith only [le,r_hi,a.pos]
  obtain ⟨i,hi,le,rfl⟩ := inside_ray m v.pos
  rw [go_dist x v.geom.ng hi];linarith [a.pos,v.low.2]

theorem tube_small (p : Layout s A P) (qp : Near Q P D) (hd : 0<D)
    (ray : Shot P x d l) (nd : N d=1) (hl : 0 < l)
    (mb : b ∈ Q) (member : z ∈ part b) (size : b.scale ≤ 64*D)
    (near : dist (go x d k) z ≤ D) (low : 49*D < k) (high : 49*D < l-k) :
    b.scale ≤ 6*D := by
  obtain ⟨y,e,f,g,u,v,close⟩ := foot member
  obtain ⟨t0,mt0,d0⟩ := qp _ (vertex_in (show Hub Q y from ⟨_,mb,v.point⟩).vertex)
  have pre : dist (go x d k) y ≤ D+61/100*b.scale := by
    linarith only [near,close,dist_triangle (go x d k) z y]
  have delta : dist (go x d k) t0 ≤ 2*D+61/100*b.scale := by
    linarith only [pre,d0,dist_triangle (go x d k) y t0]
  have mem := interior p ray nd hl (by linarith : 0 ≤ k) (by linarith) mt0 (by linarith) (by linarith)
  obtain ⟨j,_,_,rfl⟩ := inside_ray mem hl
  have bound := abs_le.mp (show |k-j| ≤ 2*D+61/100*b.scale by rw [← go_gap x nd];exact delta)
  have tiny : b.scale ≤ 16*D := by
    by_contra! large
    exact strip_cross p qp hd ray nd hl mb v.point large (by rw [dist_comm];exact d0)
      (by linarith) (by linarith)
  by_contra! over
  have parallel {w : V} {m : ℝ} (shot : Shot Q y w m) (nw : N w=1)
      (hm : b.scale/2 ≤ m) : w=d ∨ w= -d := by
    have pp := half_pos b.pos
    obtain ⟨t,mt,dt⟩ := qp _ (on_rail shot (by linarith) pp.le hm)
    have limit : dist (go x d k) t ≤ 20*D := by
      linarith only [dist_triangle (go x d k) y t,pre,dist_triangle y (go y w (b.scale/2)) t,
        dist_comm y (go y w (b.scale/2)),go_dist y nw pp.le,dt,tiny,hd]
    obtain ⟨i,_,_,rfl⟩ := inside_ray
      (interior p ray nd hl (by linarith : 0≤k) (by linarith) mt (by linarith) (by linarith)) hl
    exact line_pair (compass_shot shot nw (by linarith)) (compass_shot ray nd hl) hd
      (k:=0) (m:=b.scale/2) (l:=j) (n:=i)
      (by rw [show go y w 0=y by simp [go]];exact d0) dt (by linarith)
  have left := parallel (v.axisShot mb) v.geom.nd le_rfl
  have right := parallel (v.railShot mb) v.geom.nf (half_lt b.pos).le
  have ne := v.geom.df
  have opp := v.geom.gap
  grind

theorem short_cluster {a : Block} {w : Plane} (hx : x ∈ part a) (hy : y ∈ part a)
    (hx' : dist z x ≤ D) (hy' : dist w y ≤ D) (hd : 0 < D) (small : a.scale ≤ 6*D) :
    dist z w < 19*D := by
  have large : 2+u ≤ 11/4 := by unfold u;linarith only [r_hi]
  have cost := (part_sharp hx hy).trans (mul_le_mul_of_nonneg_right large a.pos.le)
  linarith only [hd,small,hx',hy',cost,dist_triangle z x w,dist_triangle_right x w y]

end Oct.Narrow
#print axioms Oct.Narrow.tube_small
#print axioms Oct.Narrow.short_cluster
