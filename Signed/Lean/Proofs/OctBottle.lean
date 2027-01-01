import OctMST
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Max

/-! Path thresholds are computed on the full label type, before restriction. -/
set_option autoImplicit false
noncomputable section
namespace Oct.MST
open Finset Relation

variable {α β : Type*} {d : α → α → ℝ} {e : β → β → ℝ} {a b c : α} {t u : ℝ}

def Reach (d : α → α → ℝ) (t : ℝ) (a b : α) : Prop :=
  ReflTransGen (fun i j => d i j ≤ t) a b

def levels (d : α → α → ℝ) (a b : α) := {r | 0 ≤ r ∧ Reach d r a b}

def bottle (d : α → α → ℝ) (a b : α) : ℝ := sInf (levels d a b)

theorem levels_nonempty (d : α → α → ℝ) (a b : α) : (levels d a b).Nonempty :=
  ⟨max 0 (d a b), le_max_left _ _, .single (le_max_right _ _)⟩

theorem bottle_nonneg (d : α → α → ℝ) (a b : α) : 0 ≤ bottle d a b :=
  le_csInf (levels_nonempty d a b) (fun _ hr => hr.1)

theorem bottle_le (ht : 0 ≤ t) (hp : Reach d t a b) : bottle d a b ≤ t :=
  csInf_le (show BddBelow (levels d a b) from ⟨0, fun _ hr => hr.1⟩) ⟨ht,hp⟩

theorem bottle_edge (hd : 0 ≤ d a b) : bottle d a b ≤ d a b :=
  bottle_le hd (.single le_rfl)

@[simp] theorem bottle_self (d : α → α → ℝ) (a : α) : bottle d a a = 0 :=
  le_antisymm (bottle_le le_rfl .refl) (bottle_nonneg d a a)

theorem Reach.map (p : Reach d t a b) (f : α → β)
    (h : ∀ i j, d i j ≤ t → e (f i) (f j) ≤ u) : Reach e u (f a) (f b) := by
  unfold Reach at *
  induction p with
  | refl => exact .refl
  | tail _ hbc ih => exact .tail ih (h _ _ hbc)

theorem Reach.mono (p : Reach d t a b) (h : t ≤ u) : Reach d u a b :=
  p.map id (fun _ _ hi => hi.trans h)

theorem reach_of_lt (h : bottle d a b < t) : Reach d t a b := by
  obtain ⟨r,hr,hlt⟩ := exists_lt_of_csInf_lt (levels_nonempty d a b) h
  exact Reach.mono hr.2 hlt.le

theorem bottle_symm (h : ∀ i j, d i j = d j i) (a b : α) :
    bottle d a b = bottle d b a := by
  have aux (x y : α) : bottle d y x ≤ bottle d x y := by
    apply le_csInf (levels_nonempty d x y)
    intro r hr
    apply bottle_le hr.1
    have p := hr.2
    clear hr
    unfold Reach at *
    induction p with
    | refl => exact .refl
    | @tail b c _ he ih =>
      exact ih.head (show d c b ≤ r by rw [h]; exact he)
  exact le_antisymm (aux b a) (aux a b)

theorem bottle_tri (d : α → α → ℝ) (a b c : α) :
    bottle d a c ≤ max (bottle d a b) (bottle d b c) := by
  by_contra! h
  obtain ⟨t,ht,hu⟩ := exists_between h
  have p := reach_of_lt ((le_max_left _ _).trans_lt ht)
  have q := reach_of_lt ((le_max_right _ _).trans_lt ht)
  exact (not_le.mpr hu) (bottle_le ((bottle_nonneg d a b).trans
    ((le_max_left _ _).trans ht.le)) (ReflTransGen.trans p q))

theorem bottle_ultra (h : ∀ i j, d i j = d j i) : Ultra (bottle d) :=
  ⟨bottle_self d, bottle_symm h, bottle_tri d, bottle_nonneg d⟩

theorem bottle_greatest {B : α → α → ℝ} (h : Ultra B)
    (hB : ∀ i j, B i j ≤ d i j) (a b : α) : B a b ≤ bottle d a b := by
  apply le_csInf (levels_nonempty d a b)
  intro t ht
  obtain ⟨h0,p⟩ := ht
  unfold Reach at p
  induction p with
  | refl => simpa [h.self]
  | @tail b c _ he ih => exact (h.tri a b c).trans (max_le ih ((hB b c).trans he))

theorem bott_map (f : α → β) (h : ∀ i j, e (f i) (f j) ≤ d i j) (a b : α) :
    bottle e (f a) (f b) ≤ bottle d a b := by
  apply le_csInf (levels_nonempty d a b)
  intro t ht
  exact bottle_le ht.1 (Reach.map ht.2 f fun i j hi => (h i j).trans hi)

/-- Closed threshold connectivity, including null fibres. -/
theorem reach_at [Finite α] (d : α → α → ℝ) (a b : α) :
    Reach d (bottle d a b) a b := by
  classical
  let _ := Fintype.ofFinite α
  let E := (univ : Finset (α × α)).filter fun p => bottle d a b < d p.1 p.2
  obtain ⟨u,lt,gap⟩ : ∃ u, bottle d a b < u ∧ ∀ i j, d i j ≤ u → d i j ≤ bottle d a b := by
    by_cases h : E.Nonempty
    · obtain ⟨p,hp,hmin⟩ := E.exists_min_image (fun p => d p.1 p.2) h
      obtain ⟨u,hu,hv⟩ := exists_between (mem_filter.mp hp).2
      refine ⟨u,hu,?_⟩
      intro i j hij
      by_contra! hlt
      exact (not_le.mpr hv) ((hmin (i,j) (mem_filter.mpr ⟨mem_univ _,hlt⟩)).trans hij)
    · refine ⟨bottle d a b + 1,by linarith,?_⟩
      intro i j _
      by_contra! hlt
      exact h ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hlt⟩⟩
  exact Reach.map (reach_of_lt lt) id gap

theorem bottle_iff [Finite α] (ht : 0 ≤ t) : bottle d a b ≤ t ↔ Reach d t a b :=
  ⟨fun h => (reach_at d a b).mono h,bottle_le ht⟩

theorem bottle_map_bound [Finite α] (f : α → β)
    {k ε : ℝ} (hk : 0 ≤ k) (he : 0 ≤ ε)
    (h : ∀ i j, e (f i) (f j) ≤ k * d i j + ε) (a b : α) :
    bottle e (f a) (f b) ≤ k * bottle d a b + ε :=
  bottle_le (add_nonneg (mul_nonneg hk (bottle_nonneg d _ _)) he)
    ((reach_at d a b).map f (fun i j hi =>
      (h i j).trans (add_le_add_left (mul_le_mul_of_nonneg_left hi hk) _)))

end Oct.MST
