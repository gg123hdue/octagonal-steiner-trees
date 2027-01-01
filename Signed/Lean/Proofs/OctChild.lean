import OctRooted
import MotionTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
noncomputable section
namespace Oct.Arbor
open Oct.Marked Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] {A : Finset X} {K : List (X × X)}
  {x y r : X}

def children (K : List (X × X)) (r x : X) := (branches K r).filter fun y => father K r y=x

theorem child_iff : y ∈ children K r x ↔ y ∈ branches K r ∧ father K r y=x := mem_filter

namespace Rooted
variable (g : Rooted K r)
include g

theorem start : children K r r = neighbours K r := by
  ext x
  rw [child_iff]
  constructor
  · rintro ⟨o,e⟩
    exact neighbour_symm (e ▸ g.member o)
  intro h
  exact (g.direction h).resolve_left (fun a => (branch_iff.mp a.1).1 rfl)

theorem rest (b : x ∈ branches K r) :
    children K r x = (neighbours K x).erase (father K r x) := by
  ext y
  rw [mem_erase,child_iff]
  constructor
  · rintro ⟨o,e⟩
    refine ⟨?_,neighbour_symm (e ▸ g.member o)⟩
    have l := g.lower o
    rw [e] at l
    rintro rfl
    exact (g.lower b).not_ge l.le
  · rintro ⟨ne,e⟩
    exact (g.direction e).resolve_left (fun a => ne a.2.symm)

theorem fewer (b : x ∈ branches K r) :
    (children K r x).card = (neighbours K x).card-1 := by
  rw [g.rest b,card_erase_of_mem (g.member b)]

end Rooted

def forks (A : Finset X) (K : List (X × X)) := nodes K \ A

theorem fork_iff : x ∈ forks A K ↔ x ∈ nodes K ∧ x ∉ A := mem_sdiff

structure Base (A : Finset X) (K : List (X × X)) (r : X) : Prop where
  tree : Trivalent A K
  leaf : r ∈ A

namespace Base
variable (h : Base A K r)
include h

theorem grow : Rooted K r := rooted h.tree h.leaf

theorem first_card : (children K r r).card = 1 := by
  rw [h.grow.start,h.tree.leaf r h.leaf]

theorem no_child (mx : x ∈ A) (ne : x ≠ r) : (children K r x).card=0 := by
  rw [h.grow.fewer (branch_iff.mpr ⟨ne,h.tree.marks mx⟩),h.tree.leaf x mx]

theorem fork_branch (hx : x ∈ forks A K) : x ∈ branches K r := by
  obtain ⟨n,a⟩ := fork_iff.mp hx
  exact branch_iff.mpr ⟨fun e => a (e.symm ▸ h.leaf),n⟩

theorem binary (hx : x ∈ forks A K) : (children K r x).card=2 := by
  rw [h.grow.fewer (h.fork_branch hx),h.tree.fork x (fork_iff.mp hx).1 (fork_iff.mp hx).2]

theorem split_parent (hy : y ∈ branches K r) :
    father K r y=r ∨ father K r y ∈ forks A K := by
  by_cases eq : father K r y=r
  · exact Or.inl eq
  refine Or.inr (fork_iff.mpr ⟨neighbour_node (h.grow.member hy),?_⟩)
  intro z
  have hy' : y ∈ children K r (father K r y) := child_iff.mpr ⟨hy,rfl⟩
  rw [card_eq_zero.mp (h.no_child z eq)] at hy'
  exact notMem_empty _ hy'

def first : X := Classical.choose (card_eq_one.mp h.first_card)
theorem unique : children K r r = {h.first} := Classical.choose_spec (card_eq_one.mp h.first_card)

def pair (x : forks A K) : Bool ≃ ↥(children K r x.val) :=
  Fintype.equivOfCardEq (by simp [h.binary x.property])

def slot : Option (↥(forks A K) × Bool) → X
  | none => h.first
  | some (x,b) => (h.pair x b).val

theorem slot_edge (i : Option (↥(forks A K) × Bool)) :
    h.slot i ∈ branches K r ∧ father K r (h.slot i)=
      match i with | none => r | some (x,_) => x.val := by
  cases i with
  | none =>
    exact child_iff.mp (show h.first ∈ children K r r by rw [h.unique];simp)
  | some p => exact child_iff.mp (h.pair p.1 p.2).property

theorem slot_inj : Function.Injective h.slot := by
  intro i j eq
  have a := (h.slot_edge i).2
  have b := (h.slot_edge j).2
  rw [eq,b] at a
  rcases i with _ | ⟨x,u⟩ <;> rcases j with _ | ⟨y,v⟩
  · rfl
  · exact ((branch_iff.mp (h.fork_branch y.property)).1 a).elim
  · exact ((branch_iff.mp (h.fork_branch x.property)).1 a.symm).elim
  · have e : y=x := Subtype.ext a
    subst y
    have f : u=v := (h.pair x).injective (Subtype.ext eq)
    rw [f]

theorem slot_onto (hy : y ∈ branches K r) : ∃ i, h.slot i=y := by
  rcases h.split_parent hy with e|e
  · have a := child_iff.mpr ⟨hy,e⟩
    rw [h.unique,mem_singleton] at a
    exact ⟨none,a.symm⟩
  · let x : forks A K := ⟨_,e⟩
    have z : y ∈ children K r x.val := child_iff.mpr ⟨hy,rfl⟩
    obtain ⟨b,eb⟩ := (h.pair x).surjective ⟨y,z⟩
    exact ⟨some (x,b),congrArg Subtype.val eb⟩

def slots : Option (↥(forks A K) × Bool) ≃ ↥(branches K r) :=
  Equiv.ofBijective (fun i => ⟨h.slot i,(h.slot_edge i).1⟩)
    ⟨fun _ _ e => h.slot_inj (congrArg Subtype.val e),
      fun y => by obtain ⟨i,e⟩ := h.slot_onto y.property;exact ⟨i,Subtype.ext e⟩⟩

end Base
end Oct.Arbor
