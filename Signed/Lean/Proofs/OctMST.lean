import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Costs on a marked subset. An insertion rule for a pseudoultrametric.
We will prove that the resulting real-valued function is the cost of
an actual spanning tree. No fixed bound on vertex count is used. -/
set_option autoImplicit false
noncomputable section
namespace Oct.MST
open Finset

variable {α : Type*}

/-- The triangle inequality is written with the intermediate point in the middle. -/
structure Ultra (B : α → α → ℝ) : Prop where
  self : ∀ x, B x x = 0
  symm : ∀ x y, B x y = B y x
  tri : ∀ x y z, B x z ≤ max (B x y) (B y z)
  nonneg : ∀ x y, 0 ≤ B x y

variable {B C : α → α → ℝ} {s t : Finset α} {x y z : α}

def fee (B : α → α → ℝ) (s : Finset α) (x : α) : ℝ :=
  if h : s.Nonempty then s.inf' h (B x) else 0

@[simp] theorem fee_empty (B : α → α → ℝ) (x : α) : fee B ∅ x = 0 := by simp [fee]

@[simp] theorem fee_single (B : α → α → ℝ) (x y : α) :
    fee B {y} x = B x y := by simp [fee]

theorem fee_le (B : α → α → ℝ) (hy : y ∈ s) (x : α) :
    fee B s x ≤ B x y := by
  rw [fee, dite_eq_left (show s.Nonempty from ⟨y,hy⟩)]
  exact inf'_le _ hy

theorem fee_eq (B : α → α → ℝ) (hs : s.Nonempty) (x : α) :
    ∃ y ∈ s, fee B s x = B x y := by
  rw [fee, dite_eq_left hs]
  exact s.exists_mem_eq_inf' hs _

theorem fee_nonneg (h : Ultra B) (s : Finset α) (x : α) : 0 ≤ fee B s x := by
  by_cases hs : s.Nonempty
  · obtain ⟨y,_,e⟩ := fee_eq B hs x
    exact e.symm ▸ h.nonneg x y
  · simp [fee,hs]

theorem fee_of_mem (h : Ultra B) (hx : x ∈ s) : fee B s x = 0 :=
  le_antisymm ((fee_le B hx x).trans_eq (h.self x)) (fee_nonneg h s x)

theorem fee_anti (B : α → α → ℝ) (hs : s.Nonempty) (hst : s ⊆ t) (x : α) :
    fee B t x ≤ fee B s x := by
  obtain ⟨y,hy,e⟩ := fee_eq B hs x
  rw [e]
  exact fee_le B (hst hy) x

theorem fee_bound (h : Ultra B) (hs : s.Nonempty) (x y : α) :
    fee B s x ≤ max (B x y) (fee B s y) := by
  obtain ⟨z,hz,e⟩ := fee_eq B hs y
  rw [e]
  exact (fee_le B hz x).trans (h.tri x y z)

variable [DecidableEq α]

theorem fee_insert (B : α → α → ℝ) (hs : s.Nonempty) (x y : α) :
    fee B (insert y s) x = min (B x y) (fee B s x) := by
  rw [fee, dite_eq_left (insert_nonempty y s), fee, dite_eq_left hs, inf'_insert]

private theorem exchange {p a b : ℝ} (ha : a ≤ max p b) (hb : b ≤ max p a) :
    min p b + a = min p a + b := by
  rcases lt_trichotomy a b with h|h|h
  · have hu : b ≤ p := (le_max_iff.mp hb).resolve_right (not_le.mpr h)
    rw [min_eq_right hu, min_eq_right (h.le.trans hu), add_comm]
  · rw [h]
  · have hu : a ≤ p := (le_max_iff.mp ha).resolve_right (not_le.mpr h)
    rw [min_eq_right (h.le.trans hu), min_eq_right hu, add_comm]

theorem fee_swap (h : Ultra B) (s : Finset α) (x y : α) :
    fee B (insert y s) x + fee B s y = fee B (insert x s) y + fee B s x := by
  rcases s.eq_empty_or_nonempty with he|hs
  · simp [he,h.symm x y]
  rw [fee_insert B hs, fee_insert B hs,h.symm y x]
  exact exchange (by rw [h.symm x y]; exact fee_bound h hs y x) (fee_bound h hs x y)

def bill (B : α → α → ℝ) : List α → ℝ
  | [] => 0
  | x::xs => fee B xs.toFinset x + bill B xs

theorem bill_perm (h : Ultra B) {u v : List α} (p : u.Perm v) : bill B u = bill B v := by
  induction p with
  | nil => rfl
  | @cons a l r p ih =>
    have e : l.toFinset = r.toFinset := by ext; simp [p.mem_iff]
    rw [bill,bill,e,ih]
  | swap a b t =>
    simp only [bill,List.toFinset_cons,← add_assoc]
    rw [fee_swap h]
  | trans _ _ ih jh => exact ih.trans jh

def mass (B : α → α → ℝ) (s : Finset α) : ℝ := bill B s.toList

@[simp] theorem mass_empty (B : α → α → ℝ) : mass B ∅ = 0 := by simp [mass,bill]

@[simp] theorem mass_single (B : α → α → ℝ) (x : α) : mass B {x} = 0 := by
  simp [mass,bill]

theorem mass_insert (h : Ultra B) (s : Finset α) (x : α) :
    mass B (insert x s) = fee B s x + mass B s := by
  by_cases hx : x ∈ s
  · rw [insert_eq_of_mem hx, fee_of_mem h hx, zero_add]
  unfold mass
  rw [bill_perm h (toList_insert hx),bill,toList_toFinset]

theorem mass_pair (h : Ultra B) (x y : α) : mass B {x,y} = B x y := by
  rw [mass_insert h,fee_single,mass_single,add_zero]

theorem mass_mono (h : Ultra B) (hs : s ⊆ t) : mass B s ≤ mass B t := by
  suffices ∀ u, mass B s ≤ mass B (u ∪ s) by
    simpa [Finset.union_eq_left.mpr hs] using this t
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u _ ih =>
    rw [insert_union, mass_insert h]
    exact ih.trans (le_add_of_nonneg_left (fee_nonneg h _ _))

theorem mass_nonneg (h : Ultra B) (s : Finset α) : 0 ≤ mass B s := by
  simpa using mass_mono h (empty_subset s)

theorem mark_strict (h : Ultra B) (hs : s.Nonempty) (hx : ∀ y ∈ s, 0 < B x y) :
    mass B s < mass B (insert x s) := by
  obtain ⟨y,hy,e⟩ := fee_eq B hs x
  rw [mass_insert h,e]
  exact lt_add_of_pos_left _ (hx y hy)

theorem mark_duplicate (h : Ultra B) (hy : y ∈ s) (hx : B x y = 0) :
    mass B (insert x s) = mass B s := by
  rw [mass_insert h, le_antisymm ((fee_le B hy x).trans_eq hx) (fee_nonneg h _ _), zero_add]

variable {β : Type*} [DecidableEq β] {D : β → β → ℝ}

theorem mass_image_le (h : Ultra B) (g : Ultra D) (f : α → β)
    {k e : ℝ} (he : 0 ≤ e) (s : Finset α)
    (hb : ∀ x ∈ s, ∀ y ∈ s, D (f x) (f y) ≤ k * B x y + e) :
    mass D (s.image f) ≤ k * mass B s + s.card * e := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hi := ih (fun u hu v hv => hb u (mem_insert_of_mem hu) v (mem_insert_of_mem hv))
    have hf : fee D (s.image f) (f x) ≤ k * fee B s x + e := by
      rcases s.eq_empty_or_nonempty with rfl|hs
      · simpa using he
      obtain ⟨y,hy,ey⟩ := fee_eq B hs x
      rw [ey]
      exact (fee_le D (mem_image_of_mem f hy) _).trans
        (hb x (mem_insert_self _ _) y (mem_insert_of_mem hy))
    rw [image_insert,mass_insert g,mass_insert h,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    linarith only [hf,hi]

theorem mass_map (h : Ultra B) (g : Ultra D) (f : α → β)
    (s : Finset α) (hb : ∀ x ∈ s, ∀ y ∈ s, D (f x) (f y) ≤ B x y) :
    mass D (s.image f) ≤ mass B s := by
  simpa using mass_image_le h g f (k:=1) (e:=0) le_rfl s
    (fun x hx y hy => by simpa using hb x hx y hy)

omit [DecidableEq α] in
theorem fee_compare (s : Finset α) (x : α) (hb : ∀ y ∈ s, B x y ≤ C x y) :
    fee B s x ≤ fee C s x := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  obtain ⟨y,hy,ey⟩ := fee_eq C hs x
  rw [ey]
  exact (fee_le B hy x).trans (hb y hy)

theorem mass_strict (h : Ultra B) (g : Ultra C)
    (dh : ∀ u ∈ s, ∀ v ∈ s, B u v ≤ C u v)
    (hx : x ∈ s) (hy : y ∈ s) (hxy : B x y < C x y) : mass B s < mass C s := by
  have hu : ({x,y} : Finset α) ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
  suffices ∀ t ⊆ s, mass B (t ∪ {x,y}) < mass C (t ∪ {x,y}) by
    simpa [union_eq_left.mpr hu] using this s (Subset.refl s)
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; simpa [mass_pair h,mass_pair g] using hxy
  | @insert a t _ ih =>
    intro ht
    have ht' := (subset_insert a t).trans ht
    rw [insert_union,mass_insert h,mass_insert g]
    exact add_lt_add_of_le_of_lt (fee_compare _ _ (fun b hb =>
      dh a (ht (mem_insert_self _ _)) b (union_subset ht' hu hb))) (ih ht')

theorem mass_of_level (h : Ultra B) {δ : ℝ} (hs : s.Nonempty)
    (eq : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → B u v = δ) :
    mass B s = (s.card - 1 : ℝ) * δ := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (not_nonempty_empty hs)
  | @insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl|h0
    · simp
    have rec0 := ih h0 (fun u hu v hv => eq u (mem_insert_of_mem hu) v (mem_insert_of_mem hv))
    obtain ⟨y,hy,e⟩ := fee_eq B h0 x
    have ne : x ≠ y := by rintro rfl; contradiction
    rw [mass_insert h,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,rec0,e,
      eq _ (mem_insert_self _ _) _ (mem_insert_of_mem hy) ne]
    ring

/-- Diminishing returns, with any nonempty base. -/
theorem diminishing (h : Ultra B) (hs : s.Nonempty) (hst : s ⊆ t) (u : Finset α) :
    mass B (u ∪ t) - mass B t ≤ mass B (u ∪ s) - mass B s := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u _ ih =>
    have e := fee_anti B (s:=u ∪ s) (t:=u ∪ t)
      (hs.mono subset_union_right) (union_subset_union (Subset.refl u) hst) a
    rw [insert_union,insert_union,mass_insert h,mass_insert h]
    linarith only [ih,e]

theorem split_le (h : Ultra B) (hx : x ∈ s) (hx' : x ∈ t) :
    mass B (s ∪ t) ≤ mass B s + mass B t := by
  have e := diminishing h (singleton_nonempty x) (singleton_subset_iff.mpr hx') s
  rw [union_eq_left.mpr (singleton_subset_iff.mpr hx),mass_single] at e
  linarith only [e]

theorem split_one_side (h : Ultra B) (hx : x ∈ s) (hx' : x ∈ t)
    (eq : mass B (s ∪ t) = mass B s + mass B t)
    (hy : y ∈ s) (hz : z ∈ t) : B y x ≤ B y z := by
  have u : ({y,x} : Finset α) ⊆ s := insert_subset hy (singleton_subset_iff.mpr hx)
  have e := diminishing h (insert_nonempty y {x}) u t
  rw [union_comm t s,eq,union_comm t {y,x},insert_union,
    union_eq_right.mpr (singleton_subset_iff.mpr hx'), mass_insert h, mass_pair h] at e
  linarith only [e,fee_le B hz y]

theorem split_necessity (h : Ultra B) (hx : x ∈ s) (hx' : x ∈ t)
    (eq : mass B (s ∪ t) = mass B s + mass B t)
    (hy : y ∈ s) (hz : z ∈ t) : B y z = max (B y x) (B x z) := by
  apply le_antisymm (h.tri y x z)
  refine max_le (split_one_side h hx hx' eq hy hz) ?_
  rw [h.symm x z,h.symm y z]
  exact split_one_side h hx' hx (by rw [union_comm,eq,add_comm]) hz hy

theorem split_sufficiency (h : Ultra B) (hx : x ∈ s) (hx' : x ∈ t)
    (eq : ∀ a ∈ s, ∀ b ∈ t, B a b = max (B a x) (B x b)) :
    mass B (s ∪ t) = mass B s + mass B t := by
  suffices ∀ u ⊆ s, mass B (u ∪ t) = mass B (insert x u) + mass B t by
    simpa [insert_eq_of_mem hx] using this s (Subset.refl s)
  intro u
  induction u using Finset.induction_on with
  | empty => intro _; simp
  | @insert a u _ ih =>
    intro hsub
    have k : insert x u ⊆ u ∪ t :=
      insert_subset (mem_union_right _ hx') subset_union_left
    have same : fee B (u ∪ t) a = fee B (insert x u) a := by
      apply le_antisymm (fee_anti B (insert_nonempty _ _) k _)
      obtain ⟨b,hb,eb⟩ := fee_eq B ((insert_nonempty x u).mono k) a
      rw [eb]
      rcases mem_union.mp hb with hv|ht
      · exact fee_le B (mem_insert_of_mem hv) a
      · rw [eq _ (hsub (mem_insert_self _ _)) _ ht]
        exact le_max_of_le_left (fee_le B (mem_insert_self _ _) _)
    rw [insert_union,insert_comm x a,mass_insert h,mass_insert h, same,
      ih ((subset_insert a u).trans hsub),add_assoc]

end Oct.MST
