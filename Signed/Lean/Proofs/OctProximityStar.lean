import OctProximityGap

/-! Explicit isolation radii at hubs and at interior points of rods. -/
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

open Oct.Model

theorem inc_link (m : Inc (Images.rods P) x y) : ∃ a ∈ P, Link a x y := by
  rcases m with m|m
  · obtain ⟨b,hb,e⟩ := List.mem_flatMap.mp m
    exact ⟨_,hb,.inl e⟩
  obtain ⟨b,hb,e⟩ := List.mem_flatMap.mp m
  exact ⟨_,hb,.inr e⟩

theorem frame_bound (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (e : Inc (Images.rods P) x y) :
    (y=go x d (a.scale/2) ∨ y=go x f (long a.scale) ∨ y=go x g k) ∧ a.scale/4 ≤ dist x y := by
  obtain ⟨b,mb,edge⟩ := inc_link e
  obtain rfl := v.point.unique p ma v.base mb edge.here
  have w := v.cover y edge
  refine ⟨w,?_⟩
  rw [dist_comm]
  rcases w with rfl|rfl|rfl
  · rw [go_dist x v.geom.nd (half_pos a.pos).le];linarith [a.pos]
  · rw [go_dist x v.geom.nf (long_pos a.pos).le];linarith [half_lt a.pos,a.pos]
  rw [go_dist x v.geom.ng v.pos.le];exact v.low.1

theorem frame_ball (p : Layout s A P) (ma : a ∈ P) (v : Frame a x d f g k)
    (hit : y ∈ ink P) (close : dist x y < a.scale/4) :
    y ∈ Plane.chords.join x (go x d (a.scale/2)) ∨
    y ∈ Plane.chords.join x (go x f (long a.scale)) ∨
    y ∈ Plane.chords.join x (go x g k) := by
  by_cases h : x=y
  · rw [← h];exact .inl (Plane.chords.left _ _)
  obtain ⟨e,me,u⟩ := hit
  have si := subdivided_gap (live p).least me (fun _ m => positive m)
    (v.transfer ma p (Set.Subset.refl _)).vertex h u
  obtain ⟨z,hz,w⟩ : ∃ z, Inc (Images.rods P) x z ∧ y ∈ Plane.chords.join x z := by
    rcases si with j|j|⟨z,hz,le⟩
    · exact ⟨e.2,.inl (by rw [j];exact me),by rw [j];exact u⟩
    · exact ⟨e.1,.inr (by rw [j];exact me),by rw [j];exact reverse u⟩
    exact (close.not_ge ((frame_bound p ma v hz).2.trans le)).elim
  rcases (frame_bound p ma v hz).1 with rfl|rfl|rfl <;> tauto

theorem interior (p : Layout s A P) (m : Shot P x d l) (nd : N d = 1)
    (hl : 0 < l) (hk : 0 ≤ k) (le : k ≤ l) (hit : y ∈ ink P)
    (lo : dist (go x d k) y < k) (hi : dist (go x d k) y < l-k) :
    y ∈ Plane.chords.join x (go x d l) := by
  obtain ⟨_,ha,e⟩ := m
  obtain ⟨i,mi,eq,ends⟩ := e.member ha
  obtain ⟨j,mj,u⟩ := hit
  by_cases same : i=j
  · rw [eq,same];exact u
  apply False.elim
  have left : dist x y < l := by
    linarith [dist_triangle x (go x d k) y,dist_comm x (go x d k),go_dist x nd hk]
  have right : dist y (go x d l) < l := by
    have along := CutImage.along (go_join x d hl hk le)
    rw [dist_comm x (go x d l),go_dist x nd hl.le] at along
    linarith [dist_triangle y (go x d k) (go x d l),dist_comm y (go x d k),dist_comm x (go x d k),go_dist x nd hk]
  have price := go_dist x nd hl.le
  apply (live p).least.separate mi mj same (z:=y) _ _ (positive mj) (CutImage.along u).le
  all_goals rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> linarith [dist_comm x y,dist_comm y (go x d l),dist_comm (go x d l) x]
end Oct.Proximity
#print axioms Oct.Proximity.interior
#print axioms Oct.Proximity.frame_ball
