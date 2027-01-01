import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Ordered chords.  Saturation gives a recursive triangulation, including
all the boundary edges, even if none were inserted before the count. -/

namespace Oct.Motion

abbrev Arcs := Finset (ℕ × ℕ)

def Ordered (A : Arcs) : Prop := ∀ e ∈ A, e.1 < e.2

def NoCross (A : Arcs) : Prop :=
  ∀ a i c j : ℕ, (a,c) ∈ A → (i,j) ∈ A → a < i → i < c → c < j → False

def window (A : Arcs) (a b : ℕ) : Arcs :=
  A.filter (fun e => a ≤ e.1 ∧ e.2 ≤ b)

inductive Fills (A : Arcs) : ℕ → ℕ → Prop
| side {a} : (a,a+1) ∈ A → Fills A a (a+1)
| split {a c b} : (a,b) ∈ A → a < c → c < b →
    Fills A a c → Fills A c b → Fills A a b

theorem Fills.root {A : Arcs} {a b : ℕ} (h : Fills A a b) : (a,b) ∈ A := by
  cases h with
  | side h => exact h
  | split h _ _ _ _ => exact h

theorem Fills.boundary {A : Arcs} {a b : ℕ} (h : Fills A a b)
    (i : ℕ) (hi : a ≤ i) (hj : i < b) : (i,i+1) ∈ A := by
  induction h with
  | @side a h => have : i = a := by omega
                 exact this.symm ▸ h
  | @split a c b _ _ _ _ _ ihl ihr =>
    by_cases h : i < c
    · exact ihl hi h
    · exact ihr (by omega) hj

/-- Split at the furthest interior neighbour of the left endpoint.
When no such neighbour exists, insert a dummy candidate at a+1. -/
theorem splitting {A : Arcs} (hn : NoCross A)
    (a b : ℕ) (hab : a+1 < b) :
    ∃ c, a < c ∧ c < b ∧
      ∀ e ∈ window A a b, e ≠ (a,b) → e ∈ window A a c ∪ window A c b := by
  let S : Finset ℕ := insert (a+1) ((Finset.range b).filter (fun j => (a,j) ∈ A))
  have hmem : a+1 ∈ S := Finset.mem_insert_self _ _
  let c := S.max' ⟨_, hmem⟩
  have left : a+1 ≤ c := S.le_max' _ hmem
  have hc : c = a+1 ∨ c < b ∧ (a,c) ∈ A := by
    simpa only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] using
      (show c ∈ S from S.max'_mem _)
  refine ⟨c, left, by omega, ?_⟩
  rintro ⟨i,j⟩ he hne
  simp only [window, Finset.mem_filter] at he
  obtain ⟨hij, hai, hjb⟩ := he
  simp only [window, Finset.mem_union, Finset.mem_filter]
  by_cases h1 : j ≤ c
  · exact Or.inl ⟨hij, hai, h1⟩
  by_cases h2 : c ≤ i
  · exact Or.inr ⟨hij, h2, hjb⟩
  exfalso
  rcases hai.eq_or_lt with h | h
  · subst i
    have hj : j < b := by
      by_contra! k
      exact hne (by rw [show j = b by omega])
    have hjS : j ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hij⟩)
    exact h1 (S.le_max' _ hjS)
  · exact hn a i c j (hc.resolve_left (by omega)).2 hij h (by omega) (by omega)

/-- Sharp outerplanar count on every interval, with a constructive equality case. -/
theorem interval_count {A : Arcs} (ho : Ordered A) (hn : NoCross A)
    (a b : ℕ) (hab : a < b) :
    (window A a b).card + 1 ≤ 2 * (b - a) ∧
    ((window A a b).card + 1 = 2 * (b - a) → Fills A a b) := by
  by_cases hshort : b = a+1
  · subst b
    have hsub : window A a (a+1) ⊆ {(a,a+1)} := by
      rintro ⟨i,j⟩ h
      simp only [window, Finset.mem_filter] at h
      have hij : i < j := ho _ h.1
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      omega
    have one := Finset.card_le_card hsub
    rw [Finset.card_singleton] at one
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (window A a (a+1)).card by omega)
    have heq := Finset.mem_singleton.mp (hsub he)
    subst e
    exact Fills.side (Finset.mem_filter.mp he).1
  obtain ⟨c, hac, hcb, hs⟩ := splitting hn a b (by omega)
  obtain ⟨hl, il⟩ := interval_count ho hn a c hac
  obtain ⟨hr, ir⟩ := interval_count ho hn c b hcb
  have hu := Finset.card_union_le (window A a c) (window A c b)
  have hu' : (window A a b).card ≤ (window A a c ∪ window A c b).card + 1 := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le (a,b) _)
    intro e he
    exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr (hs e he))
  refine ⟨by omega, fun h => ?_⟩
  have hroot : (a,b) ∈ A := by
    by_contra hn'
    have hsub : window A a b ⊆ window A a c ∪ window A c b := by
      intro e he
      exact hs e he (fun h => hn' (h ▸ (Finset.mem_filter.mp he).1))
    have := Finset.card_le_card hsub
    omega
  exact Fills.split hroot hac hcb (il (by omega)) (ir (by omega))
termination_by b - a
decreasing_by all_goals omega

theorem chord_count {A : Arcs} {n : ℕ} (hn : 2 ≤ n)
    (ho : Ordered A) (hb : ∀ e ∈ A, e.2 < n) (hc : NoCross A) :
    A.card + 3 ≤ 2*n ∧ (A.card + 3 = 2*n → Fills A 0 (n-1)) := by
  have heq : window A 0 (n-1) = A := by
    ext e
    simp only [window, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, Nat.zero_le _, by have := hb e h; omega⟩⟩
  have := interval_count ho hc 0 (n-1) (by omega)
  rw [heq] at this
  exact ⟨by omega, fun h => this.2 (by omega)⟩


/-- Crossing charts yield four strictly rounded turns.  The two active
arcs are x--z and y--w, split into a+c and b+d respectively. -/
def Rounded {V : Type} (D : V → V → ℝ) (x y z w : V) : Prop :=
  ∃ a b c d : ℝ, D x z = a+c ∧ D y w = b+d ∧
    D x y < a+b ∧ D x w < a+d ∧ D z y < c+b ∧ D z w < c+d

/-- A purely metric obstruction. One of the four pieces is shortest. -/
theorem no_rounded {V : Type} {B D : V → V → ℝ}
    (htri : ∀ x y z, B x z ≤ max (B x y) (B y z))
    (hsym : ∀ x y, B x y = B y x) (hle : ∀ x y, B x y ≤ D x y)
    {x y z w : V} (hx : B x z = D x z) (hy : B y w = D y w) :
    ¬ Rounded D x y z w := by
  rintro ⟨a, b, c, d, ex, ey, ab, ad, cb, cd⟩
  have hxy := (hle x y).trans_lt ab
  have hxw := (hle x w).trans_lt ad
  have hzy := (hle z y).trans_lt cb
  have hzw := (hle z w).trans_lt cd
  by_cases k : min a c ≤ min b d
  · rcases le_total a c with ac | ca
    · rw [min_eq_left ac, le_min_iff] at k
      have h := htri y x w
      rw [hy, ey, hsym y x] at h
      exact (not_lt_of_ge h) (max_lt (by linarith [k.2]) (by linarith [k.1]))
    · rw [min_eq_right ca, le_min_iff] at k
      have h := htri y z w
      rw [hy, ey, hsym y z] at h
      exact (not_lt_of_ge h) (max_lt (by linarith [k.2]) (by linarith [k.1]))
  · have k' := le_of_not_ge k
    rcases le_total b d with bd | db
    · rw [min_eq_left bd, le_min_iff] at k'
      have h := htri x y z
      rw [hx, ex, hsym y z] at h
      exact (not_lt_of_ge h) (max_lt (by linarith [k'.2]) (by linarith [k'.1]))
    · rw [min_eq_right db, le_min_iff] at k'
      have h := htri x w z
      rw [hx, ex, hsym w z] at h
      exact (not_lt_of_ge h) (max_lt (by linarith [k'.2]) (by linarith [k'.1]))

theorem no_third_label {V : Type} {B D : V → V → ℝ}
    (htri : ∀ x y z, B x z ≤ max (B x y) (B y z))
    (hle : ∀ x y, B x y ≤ D x y) {x y z : V} (hx : B x z = D x z)
    (ha : 0 < D x y) (hb : 0 < D y z) (hc : D x z = D x y + D y z) : False := by
  have h := htri x y z
  rw [hx, hc] at h
  exact (not_lt_of_ge h) (max_lt (by linarith [hle x y]) (by linarith [hle y z]))

theorem no_crossing {A : Arcs} {V : Type} {B D : V → V → ℝ}
    (p : ℕ → V) (htri : ∀ x y z, B x z ≤ max (B x y) (B y z))
    (hsym : ∀ x y, B x y = B y x) (hle : ∀ x y, B x y ≤ D x y)
    (active : ∀ e ∈ A, B (p e.1) (p e.2) = D (p e.1) (p e.2))
    (chart : ∀ a i c j : ℕ, (a,c) ∈ A → (i,j) ∈ A → a < i → i < c → c < j →
      Rounded D (p a) (p i) (p c) (p j)) : NoCross A := by
  intro a i c j e f h k l
  exact no_rounded htri hsym hle (active _ e) (active _ f) (chart a i c j e f h k l)

/-- Any two colours of a finite interval in which the left endpoint has
one colour have a mixed neighbouring pair provided the other occurs. -/
theorem adjacent_cut {P : ℕ → Prop} {n : ℕ} (h0 : P 0)
    (hf : ∃ i < n, ¬P i) : ∃ i, i+1 < n ∧ P i ∧ ¬P (i+1) := by
  by_contra he
  have h : ∀ i, i < n → P i := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      by_contra h'
      exact he ⟨i, hi, ih (by omega), h'⟩
  obtain ⟨i, hi, k⟩ := hf
  exact k (h i hi)

end Oct.Motion
