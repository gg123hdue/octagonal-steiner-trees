import OctChild
import MotionNetwork
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Fintype.EquivFin

/-! Order a rooted trivalent network with prescribed leaf names.
There is no test for planar embedding in this step. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Arbor
open Oct.Marked Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] {A : Finset X} {K : List (X × X)}
  {x y r : X}

namespace Base
variable (h : Base A K r)
include h

theorem number : (forks A K).card = A.card-2 := by
  have pair := Fintype.card_congr h.slots
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_coe,Fintype.card_coe,h.grow.count] at pair
  have count : (forks A K).card = (nodes K).card-A.card :=
    card_sdiff_of_subset h.tree.marks
  have ha := card_le_card h.tree.marks
  have size := h.tree.size
  omega
end Base

variable {M J : Type} [Fintype M] {f : Option M → X}

structure Names (A : Finset X) (K : List (X × X)) (f : Option M → X) : Prop where
  tree : Trivalent A K
  distinct : Function.Injective f
  marked : univ.image f=A

namespace Names
variable (h : Names A K f)
include h

theorem is_mark (b : Option M) : f b ∈ A := h.marked ▸ mem_image_of_mem f (mem_univ b)

theorem base : Base A K (f none) := ⟨h.tree,h.is_mark none⟩

theorem count : A.card=Fintype.card M+1 := by
  rw [← h.marked,card_image_of_injective _ h.distinct,card_univ,Fintype.card_option]

theorem fork_count : (forks A K).card=Fintype.card M-1 := by
  rw [h.base.number,h.count]
  omega

theorem leaf_branch (m : M) : f (some m) ∈ branches K (f none) :=
  branch_iff.mpr ⟨fun e => (by cases h.distinct e),h.tree.marks (h.is_mark _)⟩

variable (B : J ≃ ↥(forks A K))

def index : M ⊕ J → ↥(branches K (f none))
  | .inl i => ⟨_,h.leaf_branch i⟩
  | .inr j => ⟨_,h.base.fork_branch (B j).property⟩

theorem index_bij : Function.Bijective (h.index B) := by
  constructor
  · rintro (a|a) (b|b) e
    · have eq : f (some a) = f (some b) := congrArg Subtype.val e
      rw [Option.some.inj (h.distinct eq)]
    · have eq : f (some a) = (B b).val := congrArg Subtype.val e
      exact ((fork_iff.mp (B b).property).2 (eq ▸ h.is_mark (some a))).elim
    · have eq : (B a).val = f (some b) := congrArg Subtype.val e
      exact ((fork_iff.mp (B a).property).2 (eq.symm ▸ h.is_mark (some b))).elim
    · have eq : (B a).val = (B b).val := congrArg (fun t : ↥(branches K (f none)) => t.val) e
      rw [B.injective (Subtype.ext eq)]
  · intro y
    obtain ⟨ne,ym⟩ := branch_iff.mp y.property
    by_cases a : y.val ∈ A
    · rw [← h.marked] at a
      obtain ⟨_|m,_,e⟩ := mem_image.mp a
      · exact (ne e.symm).elim
      · exact ⟨.inl m,Subtype.ext e⟩
    · obtain ⟨j,e⟩ := B.surjective ⟨y.val,fork_iff.mpr ⟨ym,a⟩⟩
      exact ⟨.inr j,Subtype.ext (congrArg (fun t : ↥(forks A K) => t.val) e)⟩

def edges : M ⊕ J ≃ ↥(branches K (f none)) := Equiv.ofBijective _ (h.index_bij B)

def sources : Option (J × Bool) ≃ ↥(branches K (f none)) :=
  (Equiv.optionCongr (Equiv.prodCongr B (Equiv.refl _))).trans h.base.slots

def pair : Option (J × Bool) ≃ M ⊕ J := (h.sources B).trans (h.edges B).symm

theorem inverse_edge (i : Option (J × Bool)) :
    h.edges B (h.pair B i) = h.sources B i := (h.edges B).apply_symm_apply _

theorem next (j : J) (b : Bool) :
    father K (f none) (h.edges B (h.pair B (some (j,b)))).val = (h.edges B (.inr j)).val := by
  rw [h.inverse_edge]
  exact (h.base.slot_edge (some (B j,b))).2

theorem base_edge :
    father K (f none) (h.edges B (h.pair B none)).val = f none := by
  rw [h.inverse_edge]
  exact (h.base.slot_edge none).2

theorem inc (j : J) (b : Bool) : height K (f none) (h.edges B (.inr j)).val <
    height K (f none) (h.edges B (h.pair B (some (j,b)))).val := by
  have l := h.base.grow.lower (h.edges B (h.pair B (some (j,b)))).property
  rwa [h.next B] at l
end Names
end Oct.Arbor
