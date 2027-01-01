import OctLatticeCocycle
import OctLatticeEars

/-!
Gluing the integral frame changes on the dual tree of an abstract polygon.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset

namespace Wind

variable {V : Type*} [DecidableEq V] {D : Complex V}
    {p : V → Vec} {ρ : Finset V → Map} {α : Finset V → ℤ}

def entry (ρ : Finset V → Map) (α : Finset V → ℤ) (a : Finset V) (x : Vec) :=
  α a + (ρ a).delta (1,0) x

def Match (p : V → Vec) (ρ : Finset V → Map) (α : Finset V → ℤ) (a b : Finset V) :=
  ∀ i ∈ a, ∀ j ∈ a, i ∈ b → j ∈ b → i ≠ j →
    entry ρ α a (p j-p i) = entry ρ α b (p j-p i)

def Aligned (D : Complex V) (p : V → Vec) (ρ : Finset V → Map) (α : Finset V → ℤ) :=
  ∀ a ∈ D, ∀ b ∈ D, Match p ρ α a b

omit [DecidableEq V] in
theorem entry_neg (ρ : Finset V → Map) (α : Finset V → ℤ) (a : Finset V) (x : Vec) :
    entry ρ α a (-x) = entry ρ α a x := by rw [entry,Map.right,entry]

omit [DecidableEq V] in
theorem entry_pair (ρ : Finset V → Map) (α : Finset V → ℤ) (a : Finset V)
    {x y : Vec} (nx : x ≠ 0) (ny : y ≠ 0) :
    count ((ρ a).f x) ((ρ a).f y) - count x y = entry ρ α a y - entry ρ α a x := by
  change (ρ a).delta x y = _
  rw [Map.cocycle (t:=((1,0):Vec)) _ (by simp) nx ny,entry,entry]
  ring

omit [DecidableEq V] in
theorem Match.swap {a b : Finset V} (h : Match p ρ α a b) : Match p ρ α b a :=
  fun i hi j hj u w ne => (h i u j w hi hj ne).symm

theorem extend_match {a : Finset V} {i j v : V} (ha : a ∈ D)
    (hi : i ∈ a) (hj : j ∈ a) (fresh : v ∉ vertices D)
    (h : Aligned D p ρ α) (β : Finset V → ℤ)
    (agree : ∀ b ∈ D, β b = α b)
    (val : entry ρ β {v,i,j} (p j-p i) = entry ρ β a (p j-p i)) :
    Aligned (insert {v,i,j} D) p ρ β := by
  have old : Aligned D p ρ β := by
    intro b hb c hc x hx y hy ux uy ne
    have g := h b hb c hc x hx y hy ux uy ne
    unfold entry at *
    rwa [agree b hb,agree c hc]
  have new (b : Finset V) (hb : b ∈ D) : Match p ρ β {v,i,j} b := by
    intro x hx y hy xb yb ne
    have xv : x ≠ v := fun e => fresh (e ▸ in_vertices hb xb)
    have yv : y ≠ v := fun e => fresh (e ▸ in_vertices hb yb)
    simp [xv] at hx
    simp [yv] at hy
    have reverse : entry ρ β {v,i,j} (p i-p j) = entry ρ β a (p i-p j) := by
      rw [← neg_sub (p j) (p i),entry_neg,entry_neg]; exact val
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (ne rfl).elim
    · exact val.trans (old a ha b hb _ hi _ hj xb yb ne)
    · exact reverse.trans (old a ha b hb _ hj _ hi xb yb ne)
    · exact (ne rfl).elim
  intro b hb c hc
  rcases mem_insert.mp hb with rfl|hb <;> rcases mem_insert.mp hc with rfl|hc
  · exact fun _ _ _ _ _ _ _ => rfl
  · exact new _ hc
  · exact (new _ hb).swap
  · exact old b hb c hc

theorem align (d : Polygon D) (p : V → Vec) (ρ : Finset V → Map) :
    ∃ α : Finset V → ℤ, Aligned D p ρ α := by
  induction d with
  | @start a _ =>
    refine ⟨fun _ => 0,?_⟩
    intro b hb c hc
    rw [mem_singleton.mp hb,mem_singleton.mp hc]
    exact fun _ _ _ _ _ _ _ => rfl
  | @ear B a e v _ ha he sub _ fresh ih =>
    obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp he
    obtain ⟨α,h⟩ := ih
    let β (b : Finset V) := if b = {v,i,j} then
      entry ρ α a (p j-p i) - (ρ {v,i,j}).delta (1,0) (p j-p i) else α b
    have eq (b : Finset V) (hb : b ∈ B) : β b = α b := by
      have ne : b ≠ {v,i,j} := fun e => new_face fresh {i,j} (e ▸ hb)
      simp [β,ne]
    refine ⟨β,extend_match ha (sub (by simp)) (sub (by simp)) fresh h β eq ?_⟩
    rw [entry,entry,eq a ha]
    simp [β,entry]

end Wind

end
end Oct.Lattice
