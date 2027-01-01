import OctLatticeRecord
import OctLatticeRise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Upright chains realize every sequence of positive block scales and all admissible multisets.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

variable {l r : Finset Plane} {A B : Matrix} {P Q : List Block} {a v b : Plane}

theorem Upright.many (h : Upright l A P a v) : 2 ≤ l.card := by
  obtain ⟨_,_⟩ := h.layout.size
  omega

theorem Upright.stack (h : Upright l A P a v) (g : Upright r B Q v b) :
    Upright (l ∪ r) (fuse l v A B) (P++Q) a b := by
  have joint : l ∩ r = {v} := by
    ext z
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hl,hr⟩
      exact (h.span z hl).2.antisymm (g.span z hr).1
    rintro rfl
    exact ⟨h.top,g.bottom⟩
  have d : Divide (l ∪ r) l r v := ⟨rfl,joint,h.many,g.many⟩
  refine ⟨Layout.join d h.layout g.layout ?_,mem_union_left _ h.bottom,
    mem_union_right _ g.top,?_⟩
  · intro x hx y hy
    rw [← h.layout.tracks _ hx _ h.top,← g.layout.tracks _ g.bottom _ hy]
    exact (max_le_max (under hx h.top) (under g.bottom hy)).trans
      ((h.span _ hx).2.dominates (g.span _ hy).1)
  intro x hx
  rcases mem_union.mp hx with u|w
  · obtain ⟨r,t⟩ := h.span x u
    exact ⟨r,t.trans (g.span _ g.top).1⟩
  obtain ⟨r,t⟩ := g.span x w
  exact ⟨(h.span _ h.top).1.trans r,t⟩

theorem construct (a : Plane) (L : List ℝ) (ne : L ≠ []) (pos : ∀ t ∈ L, 0 < t) :
    ∃ s A P b, Upright s A P a b ∧ P.map Block.scale = L := by
  induction L generalizing a with
  | nil => contradiction
  | cons t L ih =>
    have ht := pos t (by simp)
    have h := first a t ht
    by_cases e : L = []
    · subst L
      exact ⟨_,_,_,_,h,rfl⟩
    obtain ⟨s,A,P,b,g,w⟩ := ih ((upright a t ht).place Model.p₅)
      e (fun _ y => pos _ (List.mem_cons_of_mem _ y))
    refine ⟨_,_,_,_,h.stack g,?_⟩
    simp only [List.singleton_append,List.map_cons,w]
    rfl

theorem sizes (n : ℕ) (pos : 0 < n) : ∃ s : Finset Plane, Built s ∧ s.card = 5*n+1 := by
  let L := List.replicate n (1:ℝ)
  have k : L.length = n := List.length_replicate
  have ne : L ≠ [] := by intro h; rw [h,List.length_nil] at k; omega
  have big : ∀ t ∈ L, 0 < t := by
    intro t ht
    exact (List.eq_of_mem_replicate ht).symm ▸ one_pos
  obtain ⟨s,A,P,_,h,e⟩ := construct ⟨0⟩ L ne big
  rw [← k,← e,List.length_map]
  exact ⟨s,⟨A,P,h.layout⟩,h.layout.size.2⟩

/-- Realize an arbitrary nonempty multiset satisfying the fivefold
multiplicity condition, without assuming any equality classification. -/
theorem realize (U : Multiset ℝ) (ne : U ≠ 0) (pos : ∀ t ∈ U, 0 < t)
    (five : ∀ t ∈ U, 5 ∣ U.count t) :
    ∃ s : Finset Plane, 2 ≤ s.card ∧ Exact s ∧ Built s ∧
      ∀ E, Record s E → weight dist E = terminalPrice s → edgeLengths E = U := by
  obtain ⟨V,d⟩ := Multiset.exists_smul_of_dvd_count U five
  have nz : V.toList ≠ [] := by
    intro h
    have eq : V = 0 := by rw [← Multiset.coe_toList V,h]; rfl
    exact ne (by rw [d,eq,smul_zero])
  have big (t : ℝ) (ht : t ∈ V.toList) : 0 < t := by
    apply pos
    rw [d,Multiset.mem_nsmul_of_ne_zero (by decide : (5:ℕ) ≠ 0)]
    exact Multiset.mem_toList.mp ht
  obtain ⟨s,A,P,_,h,e⟩ := construct ⟨0⟩ V.toList nz big
  refine ⟨s,h.many,h.layout.equality,⟨A,P,h.layout⟩,?_⟩
  intro E tree opt
  rw [h.layout.mst tree opt,e,Multiset.coe_toList,d]

end Assembly

end
end Oct.Lattice
