import OctOrder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A finite set of combinatorial types, independent of all height functions
used to witness well-foundedness. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Arbor
open Oct.Marked Oct.Motion Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {A : Finset X} {K : List (X × X)}
  {M J : Type} {f : Option M → X}


structure Skeleton (M J : Type) where
  out : Option (J × Bool) ≃ M ⊕ J
  good : ∃ d : M ⊕ J → ℕ, ∀ j b, d (.inr j) < d (out (some (j,b)))

namespace Skeleton
variable (t : Skeleton M J)

theorem ext (s t : Skeleton M J) (h : ∀ i, s.out i=t.out i) : s=t := by
  have e : s.out = t.out := Equiv.ext h
  cases s
  cases t
  simp only [mk.injEq]
  exact e

instance [Finite M] [Finite J] : Finite (Skeleton M J) :=
  Finite.of_injective (fun t i => t.out i)
    (fun s t e => ext s t (congrFun e))

def depth := Classical.choose t.good
abbrev child (j : J) (b : Bool) := t.out (some (j,b))
abbrev parent (e : M ⊕ J) : Tree.Node M J :=
  (t.out.symm e).map (fun p => .inr p.1)

theorem step (j : J) (b : Bool) : t.depth (.inr j)<t.depth (t.child j b) :=
  Classical.choose_spec t.good j b

theorem parent_first : t.parent (t.out none) = none := by simp [parent]
theorem parent_child (j : J) (b : Bool) : t.parent (t.child j b) = some (.inr j) := by
  simp [child,parent]

theorem node_induction (P : M ⊕ J → Prop) (base : P (t.out none))
    (next : ∀ j b, P (.inr j) → P (t.child j b)) (e : M ⊕ J) : P e := by
  generalize eq : t.depth e = n
  induction n using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    obtain ⟨i,rfl⟩ := t.out.surjective e
    rcases i with _|⟨j,b⟩
    · exact base
    exact next j b (ih _ ((t.step j b).trans_eq eq) _ rfl)

theorem junction [Nonempty J] : ∃ j, t.out none = .inr j := by
  by_contra! h
  have no (e : M ⊕ J) : ∀ j, e≠.inr j := by
    induction e using t.node_induction with
    | base => exact h
    | next j b ih => exact False.elim (ih j rfl)
  obtain ⟨j⟩ := ‹Nonempty J›
  exact no (.inr j) j rfl

end Skeleton

abbrev tip (i : Option M) : Tree.Node M J := i.map Sum.inl

structure Ordered [Fintype M] (t : Skeleton M J) (K : List (X × X)) (f : Option M → X)
    (p : Tree.Node M J → X) : Prop where
  base : Base (univ.image f) K (f none)
  marks : ∀ i, p (tip i) = f i
  inj : Function.Injective p
  forks : ∀ j, p (some (.inr j)) ∈ Arbor.forks (univ.image f) K
  branch : ∀ e, p (some e) ∈ branches K (f none)
  covers : ∀ x ∈ branches K (f none), ∃ e, p (some e)=x
  parent : ∀ e, father K (f none) (p (some e)) = p (t.parent e)

namespace Names
variable [Fintype M] (h : Names A K f) (B : J ≃ ↥(forks A K))

def skeleton : Skeleton M J :=
  ⟨h.pair B,fun e => height K (f none) (h.edges B e).val, h.inc B⟩

def label : Tree.Node M J → X
  | none => f none
  | some e => (h.edges B e).val

theorem ordered : Ordered (h.skeleton B) K f (h.label B) := by
  constructor
  · rw [h.marked];exact h.base
  · rintro (_|i) <;> rfl
  · rintro (_|a) (_|b) eq
    · rfl
    · exact ((branch_iff.mp (h.edges B b).property).1 eq.symm).elim
    · exact ((branch_iff.mp (h.edges B a).property).1 eq).elim
    · rw [(h.edges B).injective (Subtype.ext (show (h.edges B a).val=(h.edges B b).val from eq))]
  · rw [h.marked]
    intro j
    exact (B j).property
  · exact fun e => (h.edges B e).property
  · intro x hx
    obtain ⟨e,hx'⟩ := (h.edges B).surjective ⟨x,hx⟩
    exact ⟨e,congrArg Subtype.val hx'⟩
  · intro e
    obtain ⟨i,rfl⟩ := (h.skeleton B).out.surjective e
    rcases i with _|⟨j,b⟩
    · rw [Skeleton.parent_first]
      exact h.base_edge B
    · rw [Skeleton.parent_child]
      exact h.next B j b

theorem fix_count [Fintype J] (hc : Fintype.card J=Fintype.card M-1) (h : Names A K f) :
    ∃ (t : Skeleton M J) (p : Tree.Node M J → X), Ordered t K f p := by
  let b : J ≃ ↥(forks A K) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,h.fork_count,hc])
  exact ⟨_,_,h.ordered b⟩

end Names
end Oct.Arbor
