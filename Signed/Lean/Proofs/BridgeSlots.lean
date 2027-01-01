import BridgeRoad
/-! Each vertex occurs exactly once in an oppositely rooted pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f g : M ⊕ J} {j : J} {x y z : Node M J} {a b : Option M}
  {u v w : Limb M J} {m n : ℕ} {l : List (Node M J)}

namespace Limb
def slots : Limb M J → List (Node M J)
  | .tip _ i => [leaf i]
  | .fork _ j u v => joint j :: (u.slots ++ v.slots)

theorem root_mem (u : Limb M J) : u.root ∈ u.slots := by
  cases u <;> simp [slots,root]

theorem slot_count (u : Limb M J) : u.slots.length = u.edges.length + 1 := by
  induction u with
  | tip => rfl
  | fork _ _ _ _ left right =>
    simp only [slots,edges,List.length_cons,List.length_append,left,right]
    omega

end Limb

theorem Across.endpoint (h : Across T e x y) (he : z = some e ∨ z = T.parent e) :
    z = x ∨ z = y := by unfold Across at h;grind

theorem Track.covers (h : Track T τ x u) (he : e ∈ u.edges)
    (why : z = some e ∨ z = T.parent e) : z ∈ u.slots := by
  induction h with
  | tip => exact (List.not_mem_nil he).elim
  | @fork k j r s y _ _ left right il ir =>
    simp only [Limb.edges,List.mem_cons,List.mem_append] at he
    simp only [Limb.slots,List.mem_cons,List.mem_append]
    rcases he with rfl|rfl|h|h
    · rcases left.link.endpoint why with eq|eq
      · exact .inr (.inl (eq.symm ▸ r.root_mem))
      · exact .inl eq
    · rcases right.link.endpoint why with eq|eq
      · exact .inr (.inr (eq.symm ▸ s.root_mem))
      · exact .inl eq
    · exact .inr (.inl (il h))
    · exact .inr (.inr (ir h))

variable [Fintype M] [Fintype J]
theorem Glued.all_nodes (p : Glued T τ u v) (z : Node M J) :
    z ∈ u.slots ++ v.slots := by
  obtain ⟨e,why⟩ : ∃ e, z = some e ∨ z = T.parent e := by
    cases z with
    | none => exact ⟨T.outgoing none,.inr (by simp [Motion.Tree.parent])⟩
    | some e => exact ⟨e,.inl rfl⟩
  have hit := p.edges.mem_iff.mpr (show e ∈ Finset.univ.toList by simp)
  simp only [Limb.full,Limb.all,List.mem_append,List.mem_cons] at hit
  apply List.mem_append.mpr
  rcases hit with (rfl|h)|h
  · rcases p.left.link.endpoint why with eq|eq
    · exact .inl (eq.symm ▸ u.root_mem)
    · exact .inr (eq.symm ▸ v.root_mem)
  · exact .inl (p.left.covers h why)
  · exact .inr (p.right.covers h why)

theorem Glued.unique (p : Glued T τ u v) : (u.slots ++ v.slots).Nodup := by
  classical
  have hit : (u.slots ++ v.slots).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun z => List.mem_toFinset.mpr (p.all_nodes z)
  have count := p.edges.length_eq
  simp only [Limb.full,Limb.all,List.length_append,List.length_cons,Finset.length_toList,
    Finset.card_univ] at count
  rw [← Multiset.coe_nodup,← Multiset.toFinset_card_eq_card_iff_nodup]
  change (u.slots ++ v.slots).toFinset.card = (u.slots ++ v.slots).length
  rw [hit,Finset.card_univ,List.length_append,u.slot_count,v.slot_count]
  change Fintype.card (Option (M ⊕ J)) = _
  rw [Fintype.card_option]
  omega

end Oct.Bridge.Rooted
