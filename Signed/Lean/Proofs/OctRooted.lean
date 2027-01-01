import MarkedTrivalent

/-! Orient a minimum-size connected edge list from a specified leaf.
Adjoining a vertex of positive depth uses exactly one earlier endpoint.
Cardinality then rules out all loss, unused edges, loops and repetitions. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Arbor
open Oct.Marked Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] {A : Finset X} {K : List (X × X)}
  {x y r : X}

inductive Walk (K : List (X × X)) (r : X) : X → ℕ → Prop
  | root : Walk K r r 0
  | last {x y : X} {n : ℕ} : Walk K r x n → y ∈ neighbours K x → Walk K r y (n+1)

theorem walk_exists (g : Network (nodes K) K) (hr : r ∈ nodes K) (hx : x ∈ nodes K) :
    ∃ n, Walk K r x n := by
  have preserves (a : X × X) (ha : a ∈ K) :
      (∃ n, Walk K r a.1 n) ↔ (∃ n, Walk K r a.2 n) := by
    have e : a.2 ∈ neighbours K a.1 := mem_neighbours.mpr (Or.inl ha)
    exact ⟨fun ⟨_,p⟩ => ⟨_,p.last e⟩,fun ⟨_,p⟩ => ⟨_,p.last (neighbour_symm e)⟩⟩
  exact (g _ hr _ hx (fun z => ∃ n, Walk K r z n) preserves).mp ⟨0,.root⟩

def height (K : List (X × X)) (r x : X) :=
  if h : ∃ n, Walk K r x n then Nat.find h else 0

theorem height_min {n : ℕ} (p : Walk K r x n) : height K r x ≤ n := by
  rw [height,dite_eq_left (show ∃ t, Walk K r x t from ⟨_,p⟩)]
  exact Nat.find_min' _ p

theorem earlier (g : Network (nodes K) K) (hr : r ∈ nodes K) (hx : x ∈ nodes K)
    (ne : x≠r) : ∃ y ∈ neighbours K x, height K r y < height K r x := by
  have e := walk_exists g hr hx
  have p : Walk K r x (height K r x) := by rw [height,dite_eq_left e];exact Nat.find_spec e
  generalize hh : height K r x = n at p ⊢
  cases p with
  | root => exact (ne rfl).elim
  | last pre ed => exact ⟨_,neighbour_symm ed,Nat.lt_succ_of_le (height_min pre)⟩

def owner (K : List (X × X)) (r : X) (e : X × X) :=
  if height K r e.1 < height K r e.2 then e.2 else e.1

def prior (K : List (X × X)) (r : X) (e : X × X) :=
  if height K r e.1 < height K r e.2 then e.1 else e.2

def branches (K : List (X × X)) (r : X) := (nodes K).erase r

theorem branch_iff : x ∈ branches K r ↔ x≠r ∧ x ∈ nodes K := mem_erase

theorem tagged (g : Network (nodes K) K) (hr : r ∈ nodes K) (hx : x ∈ branches K r) :
    ∃ a ∈ K, owner K r a=x ∧ height K r (prior K r a) < height K r x := by
  obtain ⟨n,c⟩ := branch_iff.mp hx
  obtain ⟨y,hy,d⟩ := earlier g hr c n
  rcases mem_neighbours.mp hy with b|b
  · exact ⟨(x,y),b,by simp [owner,prior,not_lt.mpr d.le,d]⟩
  · exact ⟨(y,x),b,by simp [owner,prior,d]⟩

structure Rooted (K : List (X × X)) (r : X) : Prop where
  root : r ∈ nodes K
  connected : Network (nodes K) K
  size : K.length+1=(nodes K).card

theorem rooted (t : Trivalent A K) (h : r ∈ A) : Rooted K r :=
  ⟨t.marks h,t.connected,t.size⟩

namespace Rooted
variable (h : Rooted K r)
include h

theorem count : (branches K r).card = K.length := by
  rw [branches,card_erase_of_mem h.root,← h.size,Nat.add_sub_cancel]

theorem owners : K.toFinset.image (owner K r) = branches K r := by
  apply Eq.symm
  refine eq_of_subset_of_card_le ?_ (card_image_le.trans (K.toFinset_card_le.trans h.count.ge))
  intro a ha
  obtain ⟨e,he,o,_⟩ := tagged h.connected h.root ha
  exact mem_image.mpr ⟨e,List.mem_toFinset.mpr he,o⟩

theorem card : K.toFinset.card=K.length := by
  have e := card_image_le (s:=K.toFinset) (f:=owner K r)
  rw [h.owners,h.count] at e
  exact le_antisymm K.toFinset_card_le e

theorem injective : Set.InjOn (owner K r) (↑K.toFinset) :=
  card_image_iff.mp (by rw [h.owners,h.count,h.card])

theorem belongs {e : X × X} (he : e ∈ K) : owner K r e ∈ branches K r :=
  h.owners ▸ mem_image_of_mem (owner K r) (List.mem_toFinset.mpr he)

end Rooted

def father (K : List (X × X)) (r x : X) :=
  if a : ∃ e ∈ K, owner K r e=x then prior K r (Classical.choose a) else r

namespace Rooted
variable (h : Rooted K r)
include h

theorem known {e : X × X} (he : e ∈ K) : father K r (owner K r e) = prior K r e := by
  let w : ∃ z ∈ K, owner K r z = owner K r e := ⟨e,he,rfl⟩
  rw [father,dite_eq_left w]
  have b := Classical.choose_spec w
  rw [h.injective (List.mem_toFinset.mpr b.1) (List.mem_toFinset.mpr he) b.2]

theorem lower (hx : x ∈ branches K r) : height K r (father K r x) < height K r x := by
  obtain ⟨a,ha,rfl,e⟩ := tagged h.connected h.root hx
  rwa [h.known ha]

theorem member (hx : x ∈ branches K r) : father K r x ∈ neighbours K x := by
  obtain ⟨a,ha,rfl,_⟩ := tagged h.connected h.root hx
  rw [h.known ha,mem_neighbours]
  unfold owner prior
  split <;> simp [ha]

theorem direction (e : y ∈ neighbours K x) :
    (x ∈ branches K r ∧ father K r x=y) ∨
    (y ∈ branches K r ∧ father K r y=x) := by
  rcases mem_neighbours.mp e with e|e
  · have b := h.belongs e
    have a := h.known e
    simp only [owner,prior] at a b
    by_cases lt : height K r x < height K r y <;> simp only [lt,↓reduceIte] at a b
    · exact Or.inr ⟨b,a⟩
    · exact Or.inl ⟨b,a⟩
  · have b := h.belongs e
    have a := h.known e
    simp only [owner,prior] at a b
    by_cases lt : height K r y < height K r x <;> simp only [lt,↓reduceIte] at a b
    · exact Or.inl ⟨b,a⟩
    · exact Or.inr ⟨b,a⟩

end Rooted
end Oct.Arbor
