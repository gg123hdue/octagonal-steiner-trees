import OctLatticeFlux

/-!
An oriented triangle contributes at most one. Equality forces cyclic order.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Classical
namespace Flux
variable {V : Type} [DecidableEq V] {D B : Complex V} {p : V → Plane}
    {U : Finset V}

variable {f : Finset V} {a b c : V}

theorem one_row (reg : Regular {f} p) (sub : f ⊆ U) (n : V → ℕ)
    (u : Left {f} p a b c) : (∑ y ∈ U, edge {f} p n a y) = value n a b := by
  have hf := mem_singleton.mp u.1
  have hb : b ∈ U := sub (by rw [← hf];simp)
  rw [sum_eq_single_of_mem b hb]
  · simp [edge,show ∃ z, Left {f} p a b z from ⟨c,u⟩]
  intro y _ hy
  apply ite_eq_right
  rintro ⟨z,k⟩
  have e := hf.trans (mem_singleton.mp k.1).symm
  have f := (reg.side u).1
  have g := (reg.side u.rotate.rotate).1
  rcases Left.cyclic reg u k e with h|h|h
  · exact hy h.2.1
  · exact f h.1
  · exact g h.1.symm

theorem one (reg : Regular {f} p) (sub : f ⊆ U) (n : V → ℕ)
    (u : Left {f} p a b c) :
    weight {f} p n U = value n a b + value n b c + value n c a := by
  have hf := mem_singleton.mp u.1
  unfold weight
  rw [← sum_subset sub (f:=fun a => ∑ b ∈ U, edge {f} p n a b) (by
    intro i _ hi
    apply sum_eq_zero
    intro j _
    apply ite_eq_right
    rintro ⟨k,h⟩
    exact hi (by rw [← mem_singleton.mp h.1];simp))]
  obtain ⟨ab,ac,bc⟩ := three_distinct (reg.size _ u.1) rfl
  rw [← hf,sum_insert (by simp [ab,ac]),sum_insert (by simp [bc]),sum_singleton]
  rw [hf,one_row reg sub n u,one_row reg sub n u.rotate,one_row reg sub n u.rotate.rotate]
  ring

theorem singleton (reg : Regular {f} p) (sub : f ⊆ U) (n : V → ℕ) :
    weight {f} p n U ≤ 1 ∧
      (weight {f} p n U = 1 → ∀ i j k, Left {f} p i j k → Around (n i) (n j) (n k)) := by
  constructor
  · obtain ⟨a,b,c,_,_,_,hf⟩ := card_eq_three.mp (reg.size f (mem_singleton_self _))
    rcases reg.choose_order (i:=a) (j:=b) (k:=c) (mem_singleton.mpr hf.symm) with h|h <;>
      rw [one reg sub n h] <;> unfold value <;> split_ifs <;> omega
  intro g i j k h
  rw [one reg sub n h] at g
  unfold value at g
  unfold Around
  split_ifs at g <;> omega

theorem bound (reg : Regular D p) (sub : vertices D ⊆ U) (n : V → ℕ) :
    weight D p n U ≤ D.card ∧
      (weight D p n U = D.card → ∀ i j k, Left D p i j k → Around (n i) (n j) (n k)) := by
  induction D using Finset.induction_on with
  | empty => simp [weight,edge,Left]
  | @insert f B fresh ih =>
    have old := reg.sub (subset_insert _ _)
    have new := reg.sub (singleton_subset_iff.mpr (mem_insert_self _ _))
    have sub' : vertices B ⊆ U := by
      intro x h
      obtain ⟨a,ha,hx⟩ := mem_vertices.mp h
      exact sub (mem_vertices.mpr ⟨a,mem_insert_of_mem ha,hx⟩)
    obtain ⟨h,q⟩ := ih old sub'
    obtain ⟨g,r⟩ := singleton new ((in_vertices (mem_insert_self f B)).trans sub) n
    rw [card_insert_of_notMem fresh,← singleton_union]
    rw [add (by rwa [singleton_union]) (disjoint_singleton_left.mpr fresh)]
    refine ⟨by omega,?_⟩
    intro eq i j k pos
    rcases left_union.mp pos with u|u
    · exact r (by omega) _ _ _ u
    exact q (by omega) _ _ _ u

end Flux

end
end Oct.Lattice
