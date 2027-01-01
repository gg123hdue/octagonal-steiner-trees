import OctProximitySharpTripod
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

variable {D m : ℝ} {v w : V}

theorem cross_line (p : Layout s A P) (qp : Near Q P D) (hd : 0 < D)
    (ray : Shot P x d l) (nd : N d = 1) (hl : 0 < l) (i : Compass v)
    (near : dist (go x d k) y ≤ D)
    (low : 7*D < k) (high : 7*D < l-k)
    (hit : go y v (4*D) ∈ ink Q) : v=d ∨ v= -d := by
  obtain ⟨z,hz,le⟩ := qp _ hit
  have key : dist (go x d k) z ≤ 6*D := by
    linarith [dist_triangle (go x d k) y z,dist_triangle y (go y v (4*D)) z,
      go_dist y (compass_unit i) (show 0 ≤ 4*D by linarith),dist_comm y (go y v (4*D))]
  have member := interior p ray nd hl (by linarith : 0 ≤ k) (by linarith) hz (by linarith) (by linarith)
  obtain ⟨j,_,_,rfl⟩ := inside_ray member hl
  refine line_sharp i (compass_shot ray nd hl) (show 0 < 4*D by linarith) (k:=j-k) ?_
  have add := N_add_le ((go y v (4*D)).pt-(go x d j).pt) ((go x d k).pt-y.pt)
  rw [show (go y v (4*D)).pt-(go x d j).pt+((go x d k).pt-y.pt ) =
    (4*D) • v - (j-k) • d by simp only [go,sub_smul];abel] at add
  rw [Plane.dist_def] at near le
  linarith only [add,near,le,hd]

theorem cross_hub (p : Layout s A P) (qp : Near Q P D) (hd : 0 < D)
    (ray : Shot P x d l) (nd : N d=1) (hl : 0 < l)
    (mb : b ∈ Q) (w : hub b y) (size : 80*D ≤ b.scale)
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


theorem bar (p : Layout s A P) (qp : Near Q P D) (hd : 0<D)
    (m : Shot P x d l) (nd : N d=1) (hl : 0<l)
    (mb : b ∈ Q) (hb : hub b (go y d k)) (size : 80*D ≤ b.scale)
    (base : dist x y ≤ r*D) (far : 12*D < k) : l ≤ k + 19/2*D := by
  by_contra! bad
  obtain ⟨z,mz,near⟩ := qp _ (vertex_in (show Hub Q _ from ⟨_,mb,hb⟩).vertex)
  have h : dist (go x d k) z ≤ (r+1)*D := by
    linarith [dist_triangle (go x d k) (go y d k) z,shift_dist x y d k]
  have r0 := mul_lt_mul_of_pos_right r_hi hd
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
  have val : |k-j| ≤ (r+1)*D := by rw [← go_gap x nd];exact h
  have low : 7*D < j := by linarith [abs_le.mp val]
  have high : 7*D < l-j := by linarith [abs_le.mp val]
  exact cross_hub p qp hd m nd hl mb hb size (by rw [dist_comm];exact near) low high

end Oct.Proximity
#print axioms Oct.Proximity.bar
