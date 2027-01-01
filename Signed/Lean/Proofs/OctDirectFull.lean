import OctDirectFullShape

/-! A four-valent fork surrounded by leaves exhausts its connected component.
All remaining trivalent networks have a single tree development. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Marked Oct.Lattice Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K : Net}

private theorem entire_cross (h : Live s K) (many : 2 ≤ s.card)
    (leaf : ∀ x ∈ s, (neighbours K x).card = 1)
    {x : Plane} (hx : x ∈ nodes K) (out : x ∉ s) (arms : neighbours K x ⊆ s) :
    neighbours K x = s ∧ nodes K = insert x s := by
  let U := insert x (neighbours K x)
  have closed (i j : Plane) (adj : j ∈ neighbours K i) (hi : i ∈ U) : j ∈ U := by
    rcases mem_insert.mp hi with rfl|arm
    · exact mem_insert_of_mem adj
    have eq := card_le_one.mp (leaf i (arms arm)).le j adj x (neighbour_symm arm)
    exact mem_insert.mpr (.inl eq)
  have all : nodes K ⊆ U := by
    intro z hz
    apply (h.connected x hx z hz (fun v => v ∈ U) ?_).mp (mem_insert_self _ _)
    rintro ⟨i,j⟩ he
    have k : j ∈ neighbours K i := mem_neighbours.mpr (.inl he)
    exact ⟨closed i j k,closed j i (neighbour_symm k)⟩
  have full : neighbours K x = s := by
    apply Finset.Subset.antisymm arms
    intro y hy
    exact (mem_insert.mp (all (h.marks many hy))).resolve_left (fun e => out (e ▸ hy))
  unfold U at all
  rw [full] at all
  exact ⟨full,Finset.Subset.antisymm all (insert_subset hx (h.marks many))⟩

theorem pruned_full (many : 3 ≤ s.card) (h : Pruned s K)
    (leaf : ∀ x ∈ s, (neighbours K x).card = 1)
    (degree : ∀ x ∈ nodes K, x ∉ s → (neighbours K x).card ≤ 4)
    (isolated : ∀ x ∈ nodes K, x ∉ s → (neighbours K x).card = 4 → neighbours K x ⊆ s) :
    (∃ x ∈ nodes K, x ∉ s ∧ (neighbours K x).card = 4 ∧ neighbours K x = s ∧
      nodes K = insert x s) ∨ FullPlacement s K := by
  have two : 2 ≤ s.card := by omega
  by_cases cross : ∃ x ∈ nodes K, x ∉ s ∧ (neighbours K x).card = 4
  · obtain ⟨x,hx,out,four⟩ := cross
    exact .inl ⟨x,hx,out,four,entire_cross h.toLive two leaf hx out (isolated x hx out four)⟩
  apply Or.inr
  apply trivalent_full many h.toLive.toChosen
  refine ⟨h.toLive.nonempty two,h.toLive.marks two,h.toLive.size two,h.toLive.connected,leaf,?_⟩
  intro x hx out
  have ge := h.fork x hx out
  have le := degree x hx out
  have ne : (neighbours K x).card ≠ 4 := fun eq => cross ⟨x,hx,out,eq⟩
  omega

end Oct.Direct

#print axioms Oct.Direct.pruned_full
