import OctLatticeEars
import BridgeGeometry

/-!
Orientation of a one-based boundary numbering, with a fixed initial label.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Bridge (nextAt prevAt)

def ValidKey (n i : ℕ) : Prop := 1 ≤ i ∧ i ≤ n

def revKey (n i : ℕ) := if i=1 then 1 else n+2-i

variable {m i j : ℕ}

theorem firstKey (n : 3 ≤ m) : ValidKey m 1 := ⟨le_rfl,by omega⟩
theorem ValidKey.next (h : ValidKey m i) : ValidKey m (nextAt m i) := by
  unfold nextAt ValidKey at *
  split <;> omega
theorem ValidKey.prev (h : ValidKey m i) : ValidKey m (prevAt m i) := by
  unfold prevAt ValidKey at *
  split <;> omega
theorem ValidKey.ne_next (_h : ValidKey m i) (n : 3 ≤ m) : i ≠ nextAt m i := by
  unfold nextAt ValidKey at *
  split <;> omega
theorem ValidKey.distinct (h : ValidKey m i) (n : 3 ≤ m) :
    nextAt m i ≠ prevAt m i := by
  unfold prevAt nextAt ValidKey at *
  split_ifs <;> omega
theorem ValidKey.next_prev (h : ValidKey m i) :
    nextAt m (prevAt m i) = i := by
  unfold nextAt prevAt ValidKey at *
  split_ifs <;> omega
theorem ValidKey.prev_next (h : ValidKey m i) :
    prevAt m (nextAt m i) = i := by
  unfold nextAt prevAt ValidKey at *
  split_ifs <;> omega
theorem ValidKey.rev (h : ValidKey m i) : ValidKey m (revKey m i) := by
  unfold revKey ValidKey at *
  split <;> omega
theorem ValidKey.rev_rev (h : ValidKey m i) : revKey m (revKey m i) = i := by
  unfold revKey ValidKey at *
  split_ifs <;> omega
theorem ValidKey.rev_next (h : ValidKey m i) (n : 3 ≤ m) :
    revKey m (nextAt m i) = prevAt m (revKey m i) := by
  unfold revKey nextAt prevAt ValidKey at *
  split_ifs <;> omega

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}

abbrev count (D : Complex V) := (vertices D).card

/-- Numbering by 1,...,m, with a total indexing map whose values on unused
or invalid keys have no geometric significance. -/
structure Listing (D : Complex V) where
  key : ℕ → V
  index : V → ℕ
  many : 3 ≤ count D
  mem : ∀ i, key i ∈ vertices D
  range : ∀ x ∈ vertices D, ValidKey (count D) (index x)
  atKey : ∀ i, ValidKey (count D) i → index (key i) = i
  atVertex : ∀ x ∈ vertices D, key (index x) = x
  boundary : ∀ i, ValidKey (count D) i → Marked.Rim D {key i,key (nextAt (count D) i)}

namespace Listing
variable (L : Listing D)

def name (i : ℕ) : Label D := ⟨L.key i,L.mem i⟩

theorem inj {i j : ℕ} (hi : ValidKey (count D) i) (hj : ValidKey (count D) j)
    (h : L.key i = L.key j) : i=j := by
  rw [← L.atKey i hi,← L.atKey j hj,h]

theorem onto (x : Label D) : ∃ i, 1 ≤ i ∧ i ≤ count D ∧ L.name i = x := by
  have h := L.range x.val x.property
  exact ⟨_,h.1,h.2,Subtype.ext (L.atVertex x.val x.property)⟩

theorem inverse {x : V} (h : x ∈ vertices D) : L.name (L.index x) = (⟨x,h⟩ : Label D) :=
  Subtype.ext (L.atVertex _ h)

def reverse : Listing D where
  key i := L.key (revKey (count D) i)
  index x := revKey (count D) (L.index x)
  many := L.many
  mem _ := L.mem _
  range x hx := (L.range x hx).rev
  atKey i hi := by rw [L.atKey _ hi.rev,hi.rev_rev]
  atVertex x hx := by rw [(L.range x hx).rev_rev,L.atVertex _ hx]
  boundary := by
    intro i hi
    have hh := L.boundary _ hi.rev.prev
    rw [hi.rev.next_prev,Finset.pair_comm] at hh
    rw [hi.rev_next L.many]
    exact hh

theorem reverse_one : L.reverse.key 1 = L.key 1 := rfl

def Forward (p : V → Plane) := ∀ i, ValidKey (count D) i →
  Exposed D p (L.key i) (L.key (nextAt (count D) i))

theorem select (h : Regular D p) {i : ℕ} (hi : ValidKey (count D) i) :
    Exposed D p (L.key i) (L.key (nextAt (count D) i)) ∨
    Exposed D p (L.key (nextAt (count D) i)) (L.key i) :=
  h.select (fun he => hi.ne_next L.many (L.inj hi hi.next he)) (L.boundary i hi)

theorem onward (h : Regular D p) (s : Stars D p) {i : ℕ}
    (hi : ValidKey (count D) i)
    (hv : Exposed D p (L.key (prevAt (count D) i)) (L.key i)) :
    Exposed D p (L.key i) (L.key (nextAt (count D) i)) := by
  rcases L.select h hi with u|u
  · exact u
  obtain ⟨l,sl⟩ := s _ (L.mem i)
  obtain ⟨a,ha⟩ := sl.last h hv
  obtain ⟨b,hb⟩ := sl.last h u
  have he := congrArg List.reverse (hb.symm.trans ha)
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at he
  exact (hi.distinct L.many (L.inj hi.next hi.prev (List.cons.inj he).1)).elim

theorem propagate (h : Regular D p) (s : Stars D p)
    (init : Exposed D p (L.key 1) (L.key (nextAt (count D) 1))) : L.Forward p := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases he : i = 1
    · subst i; exact init
    apply L.onward h s hi
    have hh : prevAt (count D) i < i := by
      have hh := hi.1
      rw [prevAt,ite_eq_right he]
      omega
    have hp := ih _ hh hi.prev
    rw [hi.next_prev] at hp
    exact hp

theorem orient (d : Polygon D) (h : Regular D p) : L.Forward p ∨ L.reverse.Forward p := by
  have s := ordered_stars d h
  have first := firstKey L.many
  rcases L.select h first with f|f
  · exact Or.inl (L.propagate h s f)
  · right
    apply L.reverse.propagate h s
    apply L.reverse.onward h s first
    have he : revKey (count D) (prevAt (count D) 1) = nextAt (count D) 1 := by
      have hm := L.many
      unfold revKey prevAt nextAt
      split_ifs <;> omega
    change Exposed D p (L.key (revKey (count D) (prevAt (count D) 1))) (L.key 1)
    rw [he]
    exact f

theorem star (d : Polygon D) (h : Regular D p) (o : L.Forward p)
    {i : ℕ} (hi : ValidKey (count D) i) :
    ∃ t, Star D p (L.key i)
      (L.key (nextAt (count D) i)::(t++[L.key (prevAt (count D) i)])) := by
  obtain ⟨l,sl⟩ := ordered_stars d h _ (L.mem i)
  have hl := o _ hi.prev
  rw [hi.next_prev] at hl
  obtain ⟨w,rfl⟩ := sl.split h (o _ hi) hl (fun he =>
    hi.distinct L.many (L.inj hi.next hi.prev he))
  exact ⟨w,sl⟩

end Listing

end
end Oct.Lattice
