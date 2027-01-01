import OctApex
import OctLatticeTripod

/-! The three marked case is charged directly in the limiting unit
triangle. The possible zero arm lengths are immaterial here. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.Motion Oct.Lattice Numbering Finset Filter
open scoped Topology Classical

variable {m j : ℕ} {R L : ℝ}

namespace Apex
abbrev Y := Tree (Fin 2) (Fin 1)
abbrev feet (A : Y) : Arbor.Skeleton (Fin 2) (Fin 1) :=
  ⟨A.outgoing,A.depth,A.step⟩

theorem root (A : Y) : A.outgoing none = .inr 0 := by
  obtain ⟨j,h⟩ := (feet A).junction
  rw [Subsingleton.elim j 0] at h
  exact h

theorem fork (A : Y) (i : Fin 2) : A.parent (.inl i) = some (.inr 0) := by
  obtain ⟨_|⟨j,b⟩,h⟩ := A.outgoing.surjective (Sum.inl i)
  · rw [root] at h; contradiction
  rw [Tree.parent,← h,Equiv.symm_apply_apply]
  rw [Subsingleton.elim j 0]
  rfl

theorem triple (U : DiskAt 3) {a b c : ListAt 3 3} (h : a≠b) (k : a≠c) (e : b≠c) :
    ({a,b,c} : Finset _) ∈ U.faces := by
  have all : Fintype.card (ListAt 3 3) = 3 := by decide
  have v : ({a,b,c}:Finset _) = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,all]
    simp [h,k,e])
  obtain ⟨f,hf,_⟩ := mem_vertices.mp (U.full a)
  have vf := eq_of_subset_of_card_le (subset_univ f)
    (show univ.card ≤ f.card by rw [card_univ,all,U.polygon.card f hf])
  rw [v,← vf]
  exact hf

theorem three {U : DiskAt 3} {p : CoordAt 3} {A : Y} {s : ℝ}
    {d : Fin 2 ⊕ Fin 1 → ℝ} {home : Option (Fin 2) ≃ Label U.faces}
    (h : Apex U p A s d home) : False := by
  let f := fun i => (home i).val
  have inj : Function.Injective f := fun _ _ e => home.injective (Subtype.ext e)
  have tri : UnitTri (p (f (some 0))-p (f none)) (p (f (some 1))-p (f none)) :=
    h.unit.tri (triple U (inj.ne (by decide : none≠some (0 : Fin 2)))
      (inj.ne (by decide : none≠some (1 : Fin 2)))
      (inj.ne (by decide : some (0 : Fin 2)≠some 1)))
  obtain ⟨D⟩ := h.drawing
  let c := fun i => U.coords p (D.lift i)
  let y := c (some (.inr 0))
  have term (i : Option (Fin 2)) : c (i.map Sum.inl) = p (f i) := by
    unfold c
    rw [D.mark]
    exact U.at_coords p (f i)
  have edge (i : Fin 2 ⊕ Fin 1) : N (c (some i) - c (A.parent i)) = d i := by
    have bound : 0 ≤ s ∧ s ≤ 1 := by rcases h.pure with rfl|rfl <;> simp
    unfold c
    rw [D.developed,D.developed,add_sub_add_left_eq_sub,A.difference]
    exact edge_charge bound.1 bound.2 _ (h.nonneg _)
  have start : N (y-p (f none)) = d (.inr 0) := by
    have r0 : A.parent (.inr 0) = none := by
      rw [Tree.parent,← root A,Equiv.symm_apply_apply];rfl
    rw [← term]
    have k := edge (.inr 0)
    rw [r0] at k
    exact k
  have other (i : Fin 2) : N (p (f (some i))-y) = d (.inl i) := by
    have k := edge (.inl i)
    rw [fork] at k
    rw [←term]
    exact k
  have gt := tri.tripod_strict (y-p (f none))
  rw [start,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,other,other] at gt
  have lt := h.bad
  rw [h.exact_cost,h.price] at lt
  change (∑ i : Fin 2 ⊕ Fin 1, d i) < _ at lt
  rw [Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_one] at lt
  unfold alpha at lt
  norm_num at lt
  linarith only [gt,lt]

theorem four {U : DiskAt m} {p : CoordAt m} {A : Flow m} {s : ℝ} {d : Lengths m}
    {home : Option (Fin (m-1)) ≃ Label U.faces} (h : Apex U p A s d home) : 4 ≤ m := by
  have a := h.first.three
  by_contra! lt
  have e : m=3 := by omega
  subst m
  exact three h

end Apex
end Oct.Extremal
