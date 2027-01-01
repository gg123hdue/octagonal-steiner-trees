import MarkedEdgeSplit

/-!
An uncut minimum has no unmarked label as a vertex. Marks have
degree one, and no label lies in the open metric interval of a link.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {X I : Type} [DecidableEq I] [DecidableEq X] {d : X → X → ℝ}
  {A : Finset X} {K L : List (X × X)} {x y z : X} {s : Finset I} {label : I → X}

def Pull (K : List (X × X)) (x y : X) (L : List (X × X)) : Prop :=
  K.Perm ((x,y)::L) ∨ K.Perm ((y,x)::L)

theorem pull_out (h : y ∈ neighbours K x) : ∃ L, Pull K x y L := by
  rcases mem_neighbours.mp h with a|a
  · exact ⟨_,Or.inl (List.perm_cons_erase a)⟩
  · exact ⟨_,Or.inr (List.perm_cons_erase a)⟩

theorem Pull.at_x (h : Pull K x y L) :
    neighbours K x = insert y (neighbours L x) := by
  ext z
  rw [mem_insert,mem_neighbours,mem_neighbours]
  rcases h with h|h <;> rw [h.mem_iff,h.mem_iff] <;> simp <;> grind

omit [DecidableEq X] in
theorem Pull.optimal (h : Pull K x y L) (g : Optimal d A K) :
    Optimal d A ((x,y)::L) := by
  rcases h with e|e
  · exact g.perm e
  · exact (g.perm e).swap

theorem node_neighbour (hx : x ∈ nodes K) : (neighbours K x).Nonempty := by
  obtain ⟨⟨a,b⟩,k,u⟩ := mem_nodes.mp hx
  rcases u with rfl|rfl
  · exact ⟨b,mem_neighbours.mpr (Or.inl k)⟩
  · exact ⟨a,mem_neighbours.mpr (Or.inr k)⟩

namespace Optimal

theorem neighbour_ne (h : Optimal d A K) (k : y ∈ neighbours K x) : x ≠ y := by
  rcases mem_neighbours.mp k with e|e
  · exact h.distinct e
  · exact (h.distinct e).symm

theorem clear (h : Optimal d (s.image label) K)
    (pos : ∀ x y, x ≠ y → 0 < d x y) (uc : Extremal.Uncut d label s)
    (k : y ∈ neighbours K x) (i : I) (on : d x (label i) + d (label i) y = d x y) :
    label i=x ∨ label i=y := by
  obtain ⟨L,t⟩ := pull_out k
  exact ((t.optimal h).label_split pos uc i on).imp And.left And.left

theorem label_degree (h : Optimal d (s.image label) K)
    (pos : ∀ x y, x ≠ y → 0 < d x y) (uc : Extremal.Uncut d label s)
    {i : I} (k : label i ∈ nodes K) : (neighbours K (label i)).card = 1 := by
  obtain ⟨y,hy⟩ := node_neighbour k
  obtain ⟨L,t⟩ := pull_out hy
  have on : d (label i) (label i) + d (label i) y = d (label i) y := by
    rw [h.travel.refl,zero_add]
  have all := ((t.optimal h).label_split pos uc i on).resolve_right
    (fun w => h.neighbour_ne hy w.1)
  have empty : neighbours L (label i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    rcases mem_neighbours.mp hz with e|e
    · exact all.2 _ e (Or.inl rfl)
    · exact all.2 _ e (Or.inr rfl)
  rw [t.at_x,empty];simp

theorem leaf (h : Optimal d (s.image label) K)
    (pos : ∀ x y, x ≠ y → 0 < d x y) (uc : Extremal.Uncut d label s)
    (many : 2 ≤ (s.image label).card) :
    ∀ x ∈ s.image label, (neighbours K x).card = 1 := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact h.label_degree pos uc (h.marks many (mem_image_of_mem _ hi))

theorem unlabelled (h : Optimal d (s.image label) K)
    (pos : ∀ x y, x ≠ y → 0 < d x y) (uc : Extremal.Uncut d label s)
    (hx : x ∈ nodes K) (out : x ∉ s.image label) : ∀ i, x ≠ label i := by
  intro i eq
  subst x
  have e := h.label_degree pos uc hx
  have k := h.branch hx out
  omega

end Optimal
end Oct.Marked
