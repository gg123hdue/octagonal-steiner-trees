import MotionPositive

/-! The finite strict side tests imply positivity. In particular there
is no a priori restriction to an open chamber in the rank theorem. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion

theorem area_cont {X : Type} [TopologicalSpace X] {a b c : X → XY}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => area (a x) (b x) (c x)) := by
  unfold area det
  fun_prop

namespace Mesh
variable {V : Type} [DecidableEq V] (T : Mesh V) (p : V → XY)
  {i j k l : V} {f g : Face T.faces}

include p in
theorem side_mem {x : T.Pt} (a : T.Triangle f i j k) (b : T.Triangle g i j l)
    (hx : x ∈ panel T.faces f) (hk : x.val k = 0) : x ∈ panel T.faces g := by
  have clear (u : V) (hi : u ≠ i) (hj : u ≠ j) : x.val u = 0 := by
    by_cases e : u = k
    · rwa [e]
    exact hx.2.1 u (by simp [a.eq,hi,hj,e])
  refine ⟨hx.1,fun u hu => clear u (fun e => hu (by simp [b.eq,e]))
    (fun e => hu (by simp [b.eq,e])),?_⟩
  have sum := (T.tri_repr p a hx).1
  rw [hk,add_zero] at sum
  simp [b.eq,b.ij,b.ik,b.jk,clear l b.ik.symm b.jk.symm,sum]

theorem cross_inj (a : T.Triangle f i j k) (b : T.Triangle g i j l)
    (sign : area (p i) (p j) (p k) * area (p i) (p j) (p l) < 0)
    (x : T.Pt) (hx : x ∈ panel T.faces f) (y : T.Pt) (hy : y ∈ panel T.faces g)
    (eq : T.coords p x = T.coords p y) : x = y := by
  have u := T.tri_area p a hx
  rw [eq, T.tri_area p b hy] at u
  have hk : x.val k = 0 := by
    by_contra h
    have h' := lt_of_le_of_ne (hx.1 k) (Ne.symm h)
    have v := mul_neg_of_pos_of_neg h' sign
    rw [← mul_assoc,← u,mul_assoc] at v
    exact (not_lt.mpr (mul_nonneg (hy.1 l) (mul_self_nonneg _))) v
  exact T.tri_injective p b (right_ne_zero_of_mul sign.ne)
    (T.side_mem p a b hx hk) hy eq

theorem positive_near (hp : Positive T.faces (placement p)) :
    ∀ᶠ q in 𝓝 p, Positive T.faces (placement q) := by
  refine eventually_all.mpr fun f => eventually_all.mpr fun g => ?_
  by_cases adj : Adjacent f.val g.val
  case neg => exact Eventually.of_forall (fun _ e => (adj e).elim)
  have hc (i j k : V) : Continuous (fun q : V → XY => area (q i) (q j) (q k)) :=
    area_cont (continuous_apply i) (continuous_apply j) (continuous_apply k)
  by_cases same : f = g
  · subst g
    obtain ⟨i,j,k,h⟩ := T.any_triangle f
    filter_upwards [(hc i j k).continuousAt.eventually_ne (T.area_ne p hp h)]
      with q hq _ x hx y hy eq
    exact T.tri_injective q h hq hx hy (congrArg Plane.pt eq)
  obtain ⟨e,he,u,v⟩ := adj.resolve_left (fun eq => same (Subtype.ext eq))
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp he
  obtain ⟨k,a⟩ := T.complete_triangle ne (u (by simp)) (u (by simp))
  obtain ⟨l,b⟩ := T.complete_triangle ne (v (by simp)) (v (by simp))
  have sign := T.area_sign p hp same a b
  filter_upwards [((hc i j k).mul (hc i j l)).continuousAt.eventually_lt continuousAt_const sign]
    with q hq _ x hx y hy eq
  exact T.cross_inj q a b hq x hx y hy (congrArg Plane.pt eq)

end Mesh
end Oct.Motion
