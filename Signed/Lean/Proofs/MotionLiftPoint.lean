import MotionInterior

/-! One interior lift can be used simultaneously by all incident
segments. There is no need for a single-valued global inverse of the
development. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion.Mesh
variable {V : Type} [DecidableEq V] (T : Mesh V) (p : V → XY)
  {x y : T.Pt} {i j k : V} {f : Face T.faces}

include p in
theorem belongs_pair (a : T.Triangle f i j k) (hx : x ∈ panel T.faces f)
    (hk : x.val k = 0) : x.val ∈ simplex {i,j} := by
  have sum := (T.tri_repr p a hx).1
  rw [hk,add_zero] at sum
  refine ⟨hx.1,?_,by simp [a.ij,sum]⟩
  intro l h
  by_cases eq : l = k
  · rwa [eq]
  exact hx.2.1 l (by simp only [a.eq,Finset.mem_insert,Finset.mem_singleton] at *; tauto)

theorem lift_interior (hp : Positive T.faces (placement p)) (hi : T.Interior x) :
    ∀ᶠ w : (V → XY) × XY in 𝓝 (p,T.coords p x),
      ∃ y, T.Star x y ∧ T.coords w.1 y = w.2 := by
  obtain ⟨i,j,ne,u,v⟩ := T.two_positive x hi.1
  obtain ⟨f,hf⟩ := panel_cover x
  have fi := T.pos_mem hf u
  have fj := T.pos_mem hf v
  obtain ⟨k,a⟩ := T.complete_triangle ne fi fj
  have left := T.lift_face p a hf (T.area_ne p hp a) u v
  by_cases h : 0 < x.val k
  · exact left.mono fun _ e => e (Or.inl h)
  have hk := le_antisymm (not_lt.mp h) (hf.1 k)
  have other : ∃ g : Face T.faces, f ≠ g ∧ i ∈ g.val ∧ j ∈ g.val := by
    by_contra h
    apply hi.2 i j ne ⟨f.val,f.property,fi,fj,?_⟩ (T.belongs_pair p a hf hk)
    intro g hg gi gj
    by_contra eq
    exact h ⟨⟨g,hg⟩,fun e => eq (congrArg Subtype.val e.symm),gi,gj⟩
  obtain ⟨g,fg,gi,gj⟩ := other
  obtain ⟨l,b⟩ := T.complete_triangle ne gi gj
  have hg := T.side_mem p a b hf hk
  have right := T.lift_face p b hg (T.area_ne p hp b) u v
  filter_upwards [left,right,(continuous_fst.tendsto _).eventually (T.positive_near p hp)]
    with w lft rgt pos
  have sign := T.area_sign w.1 pos fg a b
  exact (gamma_or _ _ _ _ w.2 sign).elim (fun h => lft (Or.inr h)) (fun h => rgt (Or.inr h))

def Lift (q : V → XY) (x : T.Pt) (a : XY) (y : T.Pt) : Prop :=
  T.Star x y ∧ (∀ i, x = T.atLabel i → y = T.atLabel i) ∧ T.coords q y = a

theorem lift_node (hp : Positive T.faces (placement p))
    (hx : T.Interior x ∨ ∃ i, x = T.atLabel i) :
    ∀ᶠ w : (V → XY) × XY in 𝓝 (p,T.coords p x),
      (∀ i, x = T.atLabel i → w.1 i = w.2) → ∃ y, T.Lift w.1 x w.2 y := by
  rcases hx with hi | ⟨i,rfl⟩
  · filter_upwards [T.lift_interior p hp hi] with w hw _
    obtain ⟨y,a,b⟩ := hw
    exact ⟨y,a,fun i eq => (hi.1 i eq).elim,b⟩
  · exact Eventually.of_forall fun w h => ⟨T.atLabel i,fun _ e => e,fun _ e => e,
      (T.at_coords w.1 i).trans (h i rfl)⟩

theorem star_near [Finite V] (x : T.Pt) : ∀ᶠ y in 𝓝 x, T.Star x y := by
  refine eventually_all.mpr fun i => ?_
  by_cases h : 0 < x.val i
  · have c : Continuous (fun y : T.Pt => y.val i) :=
      (continuous_apply i).comp continuous_subtypeVal
    filter_upwards [continuousAt_const.eventually_lt c.continuousAt h] with y hy _
    exact hy
  · exact Eventually.of_forall fun _ v => (h v).elim

end Oct.Motion.Mesh
