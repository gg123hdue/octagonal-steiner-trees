import OctProximityLocal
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

variable {D S m : ℝ} {v w : V}

def Survey (P Q : List Block) (D S : ℝ) : Prop :=
  ∀ z ∈ ink P, ∃ b ∈ Q, 64*D < b.scale ∧ ∃ y ∈ part b, dist z y ≤ S

theorem survey_edge (w : Survey P Q D S) (m : x ∈ ink P) :
    ∃ a ∈ Q, 64*D<a.scale ∧ ∃ y d l k, hub a (go y d l) ∧ Link a y (go y d l) ∧
      Compass d ∧ N d=1 ∧ 0 < l ∧ 0≤k ∧ k≤l ∧ dist x (go y d k) ≤ S := by
  obtain ⟨a,ma,c,y,hy,v⟩ := w x m
  rw [← ink_one] at hy
  obtain ⟨b,mb,i,f,ll,t,g,h,u,n,r,a',b',eq⟩ := edge_oriented hy
  obtain rfl := List.mem_singleton.mp mb
  rw [eq] at v
  exact ⟨_,ma,c,i,f,ll,t,g,h,u,n,r,a',b',v⟩

theorem transverse (p : Layout s A P) (qp : Near Q P D) (hd : 0 < D)
    (ray : Shot P x d l) (nd : N d = 1) (hl : 0 < l) (i : Compass v)
    (near : dist (go x d k) y ≤ D)
    (low : 20*D < k) (high : 20*D < l-k)
    (hit : go y v (16*D) ∈ ink Q) : v=d ∨ v= -d := by
  obtain ⟨z,hz,le⟩ := qp _ hit
  have key : dist (go x d k) z ≤ 18*D := by
    linarith [dist_triangle (go x d k) y z,dist_triangle y (go y v (16*D)) z,
      go_dist y (compass_unit i) (show 0 ≤ 16*D by linarith),dist_comm y (go y v (16*D))]
  have member := interior p ray nd hl (by linarith : 0≤k) (by linarith) hz (by linarith) (by linarith)
  obtain ⟨j,_,_,rfl⟩ := inside_ray member hl
  refine compass_line i (compass_shot ray nd hl) (show 0 < 16*D by linarith) (k:=j-k) ?_
  have add := N_add_le ((go y v (16*D)).pt-(go x d j).pt) ((go x d k).pt-y.pt)
  rw [show (go y v (16*D)).pt-(go x d j).pt+((go x d k).pt-y.pt) =
    (16*D) • v - (j-k) • d by simp only [go,sub_smul];abel] at add
  rw [Plane.dist_def] at near le
  linarith only [add,near,le,hd]

theorem transverse_hub (p : Layout s A P) (qp : Near Q P D) (hd : 0 < D)
    (ray : Shot P x d l) (nd : N d=1) (hl : 0 < l)
    (mb : b ∈ Q) (w : hub b y) (size : 64*D < b.scale)
    (near : dist (go x d k) y ≤ D) (low : 20*D < k) (high : 20*D < l-k) : False := by
  obtain ⟨u,v,z,k',fr⟩ := w.frame
  have align {i : V} (h : i=u ∨ i=v ∨ i=z) : i=d ∨ i= -d := by
    obtain ⟨wi,_,len,bound,shot⟩ := frame_compass mb fr h
    exact transverse p qp hd ray nd hl wi near low high
      (on_rail shot (by linarith) (by linarith : 0 ≤ 16*D) (by linarith))
  have r := align (.inl rfl)
  have p' := align (.inr (.inl rfl))
  have ne := fr.geom.df
  have op := fr.geom.gap
  grind

theorem no_middle (p : Layout s A P) (qp : Near Q P D) (hd : 0 < D)
    (ray : Shot P x d l) (nd : N d=1) (hl : 0 < l)
    (mb : b ∈ Q) (w : hub b y) (size : 64*D < b.scale)
    (near : dist (go x d k) y ≤ 128*S) (low : 160*S < k) (high : 160*S < l-k)
    (hs : D ≤ S) : False := by
  obtain ⟨z,mz,hz⟩ := qp _ (vertex_in (show Hub Q y from ⟨_,mb,w⟩).vertex)
  have close : dist (go x d k) z ≤ 129*S := by linarith [dist_triangle (go x d k) y z]
  have member := interior p ray nd hl (by linarith : 0≤k) (by linarith) mz (by linarith) (by linarith)
  obtain ⟨j,_,_,rfl⟩ := inside_ray member hl
  have vals := abs_le.mp (show |k-j| ≤ 129*S by rw [← go_gap x nd];exact close)
  exact transverse_hub p qp hd ray nd hl mb w size (by rw [dist_comm];exact hz) (by linarith) (by linarith)

end Oct.Proximity
#print axioms Oct.Proximity.no_middle
