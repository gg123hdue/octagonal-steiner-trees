import MotionSector

/-! Injectivity on the entire triangular cell, proved by the
one-dimensional fiber argument. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth
namespace Oct.Motion

theorem area_rot (a b c : XY) : area b c a = area a b c := by
  simp [area,det]; ring

theorem area_swap (a b c : XY) : area b a c = -area a b c := by
  simp [area,det]; ring

namespace Mesh.Cycle.Sector
variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V} {n : ℕ}
  {p : V → XY} {hp : Positive T.faces (placement p)} {o : T.Cycle}
  {a b c : V} {x y : T.Pt} (g : o.Sector n p hp a b c)

theorem faithful : Set.InjOn (T.coords p) g.E := by
  have bl : area (p a) (p c) (p b) ≠ 0 := by
    rw [area_reverse]
    exact neg_ne_zero.mpr g.nonzero
  have br : area (p c) (p a) (p b) ≠ 0 := by
    rw [area_swap]
    exact neg_ne_zero.mpr bl
  have lr : area (p b) (p a) (p c) ≠ 0 := by
    rw [area_swap]
    exact neg_ne_zero.mpr g.nonzero
  rintro u (a₁|a₂|a₃) v (b₁|b₂|b₃) eq
  · exact g.base.inj a₁ b₁ eq
  · exact g.base.ray.hit g.left.ray bl a₁ b₂ eq
  · exact g.base.ray.reverse.hit g.right.ray.reverse br a₁ b₃ eq
  · exact (g.base.ray.hit g.left.ray bl b₁ a₂ eq.symm).symm
  · exact g.left.inj a₂ b₂ eq
  · exact g.left.ray.reverse.hit g.right.ray lr a₂ b₃ eq
  · exact (g.base.ray.reverse.hit g.right.ray.reverse br b₁ a₃ eq.symm).symm
  · exact (g.left.ray.reverse.hit g.right.ray lr b₂ a₃ eq.symm).symm
  · exact g.right.inj a₃ b₃ eq

theorem boundary {x : T.Pt} (h : x ∈ g.E) :
    g.tile.closed (T.coords p x) ∧ ¬g.tile.inside (T.coords p x) := by
  rcases h with u|u|u
  · obtain ⟨t,a,b,e⟩ := g.base.ray.segment _ u
    rw [e];exact g.tile.segment 0 2 a b
  · obtain ⟨t,a,b,e⟩ := g.left.ray.segment _ u
    rw [e];exact g.tile.segment 0 1 a b
  · obtain ⟨t,a,b,e⟩ := g.right.ray.segment _ u
    rw [e];exact g.tile.segment 1 2 a b

theorem region (ex : T.ExactSides o) : g.tile.Region g.K g.E (T.coords p) := by
  refine ⟨g.compact,T.coords_cont p,fun _ _ e => g.boundary e,
    g.faithful.mono Set.inter_subset_right,?_,?_⟩
  · intro z hz nc
    apply T.fiber_chart p hp
    intro i e
    subst z
    apply nc
    rw [T.at_coords]
    rcases g.labels hz with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · exact fun _ hx e => T.fiber_open p hp (g.interior ex hx e) (g.room hx e)

theorem base_a : T.atLabel a ∈ g.K := by
  have n := g.right.neg a (Or.inl g.left.ordered)
  simp [K,sweep_label,g.base.left,g.left.left,n.le]

theorem apex_b : T.atLabel b ∈ g.K := by
  have u := g.base.pos b ⟨g.left.ordered,g.right.ordered⟩
  simp [K,sweep_label,g.left.right,g.right.left,u.le]

theorem base_c : T.atLabel c ∈ g.K := by
  have n := g.left.neg c (Or.inr g.right.ordered)
  simp [K,sweep_label,g.base.right,g.right.right,n.le]

end Mesh.Cycle.Sector
end Oct.Motion
