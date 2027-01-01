import OctLatticeLayout

/-!
The insertion formula and the split rule with multiset-valued charges.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

namespace Spectrum

open MST

variable {s t : Finset Plane} {x y : Plane} {B C : Matrix}

/-- Ignore a zero insertion fee. This also makes the initial singleton free. -/
def charge (t : ℝ) : Multiset ℝ := if t = 0 then 0 else {t}

@[simp] theorem free : charge 0 = 0 := by simp [charge]

private theorem exchange {p a b : ℝ} (ha : a ≤ max p b) (hb : b ≤ max p a) :
    charge (min p b) + charge a = charge (min p a) + charge b := by
  rcases lt_trichotomy a b with h|h|h
  · have u : b ≤ p := (le_max_iff.mp hb).resolve_right (not_le.mpr h)
    rw [min_eq_right u,min_eq_right (h.le.trans u),add_comm]
  · rw [h]
  have u : a ≤ p := (le_max_iff.mp ha).resolve_right (not_le.mpr h)
  rw [min_eq_right (h.le.trans u),min_eq_right u,add_comm]

theorem swap (h : Ultra B) (s : Finset Plane) (x y : Plane) :
    charge (fee B (insert y s) x) + charge (fee B s y) =
      charge (fee B (insert x s) y) + charge (fee B s x) := by
  rcases s.eq_empty_or_nonempty with he|hs
  · simp [he,h.symm x y]
  rw [fee_insert B hs,fee_insert B hs,h.symm y x]
  exact exchange (by rw [h.symm x y]; exact fee_bound h hs y x) (fee_bound h hs x y)

def charges (B : Matrix) : List Plane → Multiset ℝ
  | [] => 0
  | x::xs => charge (fee B xs.toFinset x) + charges B xs

theorem perm (h : Ultra B) {u v : List Plane} (p : u.Perm v) :
    charges B u = charges B v := by
  induction p with
  | nil => rfl
  | @cons a l r p ih =>
    have e : l.toFinset = r.toFinset := by ext; simp [p.mem_iff]
    rw [charges,charges,e,ih]
  | swap a b t =>
    simp only [charges,List.toFinset_cons,← add_assoc]
    rw [swap h]
  | trans _ _ ih jh => exact ih.trans jh

def lengths (B : Matrix) (s : Finset Plane) := charges B s.toList

@[simp] theorem empty (B : Matrix) : lengths B ∅ = 0 := by simp [lengths,charges]
@[simp] theorem single (B : Matrix) (x : Plane) : lengths B {x} = 0 := by
  simp [lengths,charges]

theorem step (h : Ultra B) (s : Finset Plane) (x : Plane) :
    lengths B (insert x s) = charge (fee B s x) + lengths B s := by
  by_cases hx : x ∈ s
  · rw [insert_eq_of_mem hx,fee_of_mem h hx,free,zero_add]
  unfold lengths
  rw [perm h (toList_insert hx),charges,toList_toFinset]

theorem compare (b : Ultra B) (c : Ultra C)
    (eq : ∀ x ∈ s, ∀ y ∈ s, B x y = C x y) : lengths B s = lengths C s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x u _ ih =>
    have k : u ⊆ insert x u := subset_insert _ _
    have val : fee B u x = fee C u x := by
      apply le_antisymm

      · exact fee_compare u x (fun _ hy => (eq _ (mem_insert_self x u) _ (k hy)).le)
      exact fee_compare u x (fun _ hy => (eq _ (mem_insert_self x u) _ (k hy)).ge)
    rw [step b,step c,val,ih (fun _ ha _ hb => eq _ (k ha) _ (k hb))]

theorem uniform (h : Ultra B) {δ : ℝ} (hs : s.Nonempty)
    (eq : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → B u v = δ) :
    lengths B s = (s.card - 1) • charge δ := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (not_nonempty_empty hs)
  | @insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl|h0
    · simp
    have rec0 := ih h0 (fun u hu v hv => eq u (mem_insert_of_mem hu) v (mem_insert_of_mem hv))
    obtain ⟨y,hy,e⟩ := fee_eq B h0 x
    have ne : x ≠ y := by rintro rfl; contradiction
    have size : (insert x s).card - 1 = (s.card-1)+1 := by
      have pos := card_pos.mpr h0
      rw [card_insert_of_notMem hx]; omega
    rw [step h,size,rec0,e,eq _ (mem_insert_self _ _) _ (mem_insert_of_mem hy) ne,
      add_comm,add_smul,one_smul]

theorem split (h : Ultra B) (hx : x ∈ s) (hx' : x ∈ t)
    (eq : ∀ a ∈ s, ∀ b ∈ t, B a b = max (B a x) (B x b)) :
    lengths B (s ∪ t) = lengths B s + lengths B t := by
  suffices ∀ u ⊆ s, lengths B (u ∪ t) = lengths B (insert x u) + lengths B t by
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
    rw [insert_union,insert_comm x a,step h,step h, same,
      ih ((subset_insert a u).trans hsub),add_assoc]


end Spectrum

end Assembly

end
end Oct.Lattice
