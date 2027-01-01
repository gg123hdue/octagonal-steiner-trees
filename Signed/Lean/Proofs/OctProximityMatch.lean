import OctProximityLocate

/-! The junction matching respects all three directed rays and is unique. -/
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

variable {D : ℝ} {w d' f' g' : V} {m : ℝ}

def Safe (P : List Block) (D : ℝ) := ∀ a ∈ P, 16384*D < a.scale
theorem Safe.large (p : Safe P D) (h : 0 < D) : Large P D :=
  fun _ m => by linarith [p _ m]

theorem node_bound (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (vz : Vertex P y) (ne : x ≠ y) : a.scale/4 ≤ dist x y := by
  have path : Linked (Images.rods P) x y := by
    have gets {w : Plane} (m : Vertex P w) : ∃ i ∈ s, Linked (Images.rods P) w i := by
      obtain ⟨e,me,e₀|e₁⟩ := m
      · obtain ⟨i,hi,e⟩ := (live p).least.support me (positive me)
        exact ⟨_,hi,e₀.symm ▸ e⟩
      obtain ⟨i,hi,u⟩ := (live p).least.support me (positive me)
      rw [e₁];exact ⟨_,hi,(linked_edge me).symm.trans u⟩
    obtain ⟨i,hi,hx⟩ := gets (v.axisShot ma).vertex
    obtain ⟨j,hj,hy⟩ := gets vz
    exact (hx.trans (p.network _ hi _ hj)).trans hy.symm
  obtain ⟨r,hit,low⟩ := node_gap (live p).least path ne
  exact (frame_bound p ma v hit).2.trans low

theorem hub_unique (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (big : 8192*D < a.scale) (hz : Hub P z)
    (c : dist x y ≤ 128*D) (e : dist y z ≤ 128*D) : x=z := by
  by_contra bad
  linarith [node_bound p ma v hz.vertex bad,dist_triangle x y z,dist_nonneg (x:=x) (y:=y)]

theorem ray_match (q : Layout t B Q) (pq : Near P Q D) (hd : 0 < D)
    (ma : a ∈ P) (mb : b ∈ Q) (j : Frame a x d f g k) (u : Frame b y d' f' g' m)
    (close : dist x y ≤ 128*D) (fa : 16384*D < a.scale) (fb : 16384*D < b.scale)
    (axis : w=d ∨ w=f ∨ w=g) : w=d' ∨ w=f' ∨ w=g' := by
  obtain ⟨iw,nw,l,al,shot⟩ := frame_compass ma j axis
  have po : 0 ≤ 2050*D := by linarith
  obtain ⟨z,mz,eq⟩ := pq _ (on_rail shot (by linarith) po (by linarith))
  have room : dist y z < b.scale/4 := by
    linarith [dist_triangle y x z,dist_triangle x (go x w (2050*D)) z,go_dist x nw po,
      dist_comm y x,dist_comm x (go x w (2050*D))]
  obtain ⟨v,o,e,ee,rfl⟩ := frame_ray q mb u mz room
  have r := compass_test iw (frame_compass mb u o).1 po ee (by linarith : 0 ≤ 128*D)
    (by linarith) close (by linarith)
  rw [r];exact o

theorem match_hub (p : Layout s A P) (q : Layout t B Q)
    (ma : a ∈ P) (j : Frame a x d f g k) (pq : Near P Q D) (qp : Near Q P D)
    (la : 16384*D < a.scale) (lq : Safe Q D) (hd : 0 < D) :
    ∃ y, dist x y ≤ 128*D ∧ ∃ b ∈ Q, ∃ m, Frame b y d f g m ∨ Frame b y d g f m := by
  obtain ⟨y,⟨b,mb,e⟩,close⟩ := locate_hub p q ma j (by linarith) (lq.large hd) pq qp hd
  obtain ⟨d',f',g',m,u⟩ := e.frame
  have sub := fun w => ray_match q pq hd ma mb j u close la (lq _ mb) (w:=w)
  obtain ⟨rfl,e⟩ := j.geom.align u.geom sub
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,close,_,mb,m,.inl u⟩
  exact ⟨_,close,_,mb,m,.inr u⟩

end Oct.Proximity
#print axioms Oct.Proximity.hub_unique
#print axioms Oct.Proximity.match_hub
