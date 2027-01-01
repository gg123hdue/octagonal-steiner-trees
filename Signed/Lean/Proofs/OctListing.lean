import OctSkeleton
import Mathlib.Tactic.FinCases
set_option autoImplicit false
noncomputable section
namespace Oct.Arbor
open Oct.Marked Oct.Motion Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {A : Finset X} {K : List (X × X)}
  {M J : Type} {f : Option M → X}


private theorem separated {Y : Type*} [DecidableEq Y] (l : List Y)
    (h : l.toFinset.card=l.length) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons y l ih =>
    have b := l.toFinset_card_le
    rw [List.toFinset_cons,List.length_cons] at h
    by_cases c : y ∈ l.toFinset
    · rw [insert_eq_of_mem c] at h; omega
    rw [card_insert_of_notMem c] at h
    exact List.nodup_cons.mpr ⟨fun e => c (List.mem_toFinset.mpr e),ih (by omega)⟩

namespace Rooted
theorem sum {r : X} (h : Rooted K r) {d : X → X → ℝ}
    (sym : ∀ x y, d x y = d y x) :
    (∑ x ∈ branches K r, d (father K r x) x) = weight d K := by
  rw [← h.owners,Finset.sum_image h.injective,weight,← List.sum_toFinset _
    (separated K h.card)]
  refine sum_congr rfl fun e he => ?_
  rw [h.known (List.mem_toFinset.mp he)]
  unfold prior owner
  split
  · rfl
  · exact sym _ _
end Rooted

namespace Ordered
variable [Fintype M] {t : Skeleton M J} {p : Tree.Node M J → X} (a : Ordered t K f p)
include a
theorem adj (e : M ⊕ J) : p (some e) ∈ neighbours K (p (t.parent e)) :=
  neighbour_symm (a.parent e ▸ a.base.grow.member (a.branch e))

theorem distinct (e : M ⊕ J) : p (t.parent e) ≠ p (some e) := by
  have lt := a.base.grow.lower (a.branch e)
  rw [a.parent] at lt
  exact fun h => (lt_irrefl _ (h ▸ lt))

theorem cost [Fintype J] {d : X → X → ℝ} (sym : ∀ x y, d x y=d y x) :
    (∑ e, d (p (t.parent e)) (p (some e))) = weight d K := by
  let g (e : M ⊕ J) := p (some e)
  have inj : Function.Injective g := fun _ _ h => Option.some.inj (a.inj h)
  have eq : univ.image g = branches K (f none) := by
    ext x
    constructor
    · intro h
      obtain ⟨e,_,rfl⟩ := mem_image.mp h
      exact a.branch _
    · intro hx
      obtain ⟨e,he⟩ := a.covers x hx
      exact mem_image.mpr ⟨e,mem_univ e,he⟩
  rw [← a.base.grow.sum sym,← eq,Finset.sum_image inj.injOn]
  exact sum_congr rfl (fun e _ => by rw [← a.parent])

theorem total {x : X} (hx : x ∈ nodes K) : ∃ v, p v=x := by
  by_cases e : x=f none
  · exact ⟨none,(a.marks none).trans e.symm⟩
  obtain ⟨u,b⟩ := a.covers _ (branch_iff.mpr ⟨e,hx⟩)
  exact ⟨some u,b⟩
end Ordered
namespace Skeleton
variable (t : Skeleton M J)

abbrev fork (j : J) : Tree.Node M J := some (.inr j)

def neighbour (j : J) : Fin 3 → Tree.Node M J :=
  ![t.parent (.inr j),some (t.child j false),some (t.child j true)]

theorem different (j : J) (b : Bool) :
    t.parent (.inr j) ≠ some (t.child j b) := by
  obtain ⟨v,e⟩ := t.out.surjective (.inr j)
  rw [parent,← e,Equiv.symm_apply_apply]
  rcases v with _ | ⟨i,a⟩
  · simp
  intro h
  have eq : Sum.inr i = t.child j b := Option.some.inj h
  have l := t.step i a
  have r := t.step j b
  rw [show t.child i a=Sum.inr j from e,eq] at l
  exact lt_asymm l r

theorem separate (j : J) : Function.Injective (t.neighbour j) := by
  have e : t.child j false ≠ t.child j true := fun h => by
    have b := t.out.injective h
    simp at b
  intro a b h
  fin_cases a <;> fin_cases b <;>
    simp [neighbour,e,e.symm,t.different j,Ne.symm (t.different j false),
      Ne.symm (t.different j true)] at h ⊢
end Skeleton

namespace Ordered
variable [Fintype M] {t : Skeleton M J} {p : Tree.Node M J → X} (a : Ordered t K f p)
include a
theorem neighbour (j : J) (i : Fin 3) :
    p (t.neighbour j i) ∈ neighbours K (p (some (.inr j))) := by
  have pair (b : Bool) : p (some (t.child j b)) ∈ neighbours K (p (some (.inr j))) := by
    have e := a.adj (t.child j b)
    rwa [t.parent_child] at e
  fin_cases i
  · exact neighbour_symm (a.adj (.inr j))
  · exact pair false
  · exact pair true

theorem neighbours_all (j : J) :
    neighbours K (p (some (.inr j))) = univ.image (p ∘ t.neighbour j) := by
  have hx := fork_iff.mp (a.forks j)
  have c := a.base.tree.fork _ hx.1 hx.2
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact a.neighbour j i
  · rw [c,card_image_of_injective _ (a.inj.comp (t.separate j)),card_univ,Fintype.card_fin]

end Ordered
end Oct.Arbor
