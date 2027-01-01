import MarkedPrune

/-!
Abstract unrooted trivalent trees, using the same edge-list representation
as finite network minimization. The neighbourhood is unordered.
-/
set_option autoImplicit false
namespace Oct.Marked
open Finset

variable {X : Type*} [DecidableEq X] {K : List (X × X)} {x y : X}

def neighbours (K : List (X × X)) (x : X) : Finset X :=
  (through x K).toFinset.image (other x)

theorem mem_neighbours : y ∈ neighbours K x ↔ (x,y) ∈ K ∨ (y,x) ∈ K := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,e,rfl⟩ := mem_image.mp h
    obtain ⟨k,u⟩ := List.mem_filter.mp (List.mem_toFinset.mp e)
    have v : inc x (a,b) := of_decide_eq_true u
    by_cases eq : x=a
    · left;simpa [other,eq] using k
    · right
      have e : x=b := Or.resolve_left v eq
      rw [other,ite_eq_right eq,e]; exact k
  · rintro (h|h)
    · exact mem_image.mpr ⟨(x,y),by simp [through,inc,h],by simp [other]⟩
    · refine mem_image.mpr ⟨(y,x),by simp [through,inc,h],?_⟩
      by_cases e : x=y <;> simp [other,e]

theorem neighbour_symm (h : y ∈ neighbours K x) : x ∈ neighbours K y :=
  mem_neighbours.mpr (mem_neighbours.mp h).symm

theorem neighbour_node (h : y ∈ neighbours K x) : y ∈ nodes K := by
  rcases mem_neighbours.mp h with k|k
  · exact (touches _ k).2
  · exact (touches _ k).1

structure Trivalent (A : Finset X) (K : List (X × X)) : Prop where
  nonempty : 0 < K.length
  marks : A ⊆ nodes K
  size : K.length + 1 = (nodes K).card
  connected : Network (nodes K) K
  leaf : ∀ x ∈ A, (neighbours K x).card = 1
  fork : ∀ x ∈ nodes K, x ∉ A → (neighbours K x).card = 3

end Oct.Marked
