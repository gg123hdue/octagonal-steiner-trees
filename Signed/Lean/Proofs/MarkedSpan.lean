import MarkedCut
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
Finite networks specified by cuts. This file extracts a connected network
with fewer edges than distinct incident sites. Edges are listed with
multiplicity and no geometric general-position conditions are needed.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {X : Type*} {d : X → X → ℝ} {A B U : Finset X}
  {K L : List (X × X)} {x y : X}

structure Travel (d : X → X → ℝ) : Prop where
  refl : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  nn : ∀ x y, 0 ≤ d x y
  tri : ∀ x y z, d x z ≤ d x y + d y z

def Network (A : Finset X) (K : List (X × X)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Linked K x y

theorem weight_nil (d : X → X → ℝ) : weight d [] = 0 := rfl
theorem weight_cons (d : X → X → ℝ) (e : X × X) (K : List (X × X)) :
    weight d (e::K) = d e.1 e.2 + weight d K := rfl

theorem Travel.nonneg (h : Travel d) (K : List (X × X)) : 0 ≤ weight d K := by
  induction K with
  | nil => exact le_rfl
  | cons e K ih => exact add_nonneg (h.nn e.1 e.2) ih

theorem weight_perm (d : X → X → ℝ) (h : K.Perm L) : weight d K = weight d L :=
  (h.map fun e : X × X => d e.1 e.2).sum_eq

theorem Network.perm (n : Network A K) (h : K.Perm L) : Network A L :=
  fun x hx y hy P hp => n x hx y hy P fun e he => hp e (h.mem_iff.mp he)

theorem Network.in_nodes (n : Network A K) (ha : 2 ≤ A.card) {x : X} (hx : x ∈ A) :
    ∃ e ∈ K, x = e.1 ∨ x = e.2 := by
  by_contra! hn
  have allx (y : X) (hy : y ∈ A) : x = y := by
    apply (n _ hx _ hy (x = ·) ?_).mp rfl
    intro e he
    exact iff_of_false (hn e he).1 (hn e he).2
  have hle : A.card ≤ 1 :=
    Finset.card_le_one.mpr (fun i hi j hj => (allx _ hi).symm.trans (allx _ hj))
  omega

/-- Saturation by the edges, starting at all sites in B. -/
def Reaches (B A : Finset X) (K : List (X × X)) : Prop :=
  ∀ P : X → Prop, (∀ z ∈ B, P z) → (∀ e ∈ K, P e.1 ↔ P e.2) → ∀ z ∈ A, P z

theorem Reaches.single (h : Reaches {x} A K) : Network A K := by
  intro y hy z hz P hp
  have all : ∀ u ∈ A, P u ↔ P x := by
    apply h (fun u => P u ↔ P x)
    · intro u hu
      rw [Finset.mem_singleton.mp hu]
    · intro e he
      exact iff_congr (hp _ he) Iff.rfl
  exact (all _ hy).trans (all _ hz).symm

variable [DecidableEq X]

def nodes (K : List (X × X)) : Finset X :=
  K.toFinset.biUnion fun e => {e.1,e.2}

theorem mem_nodes : x ∈ nodes K ↔ ∃ e ∈ K, x=e.1 ∨ x=e.2 := by simp [nodes]

theorem touches (e : X × X) (he : e ∈ K) : e.1 ∈ nodes K ∧ e.2 ∈ nodes K :=
  ⟨mem_nodes.mpr ⟨e,he,Or.inl rfl⟩,mem_nodes.mpr ⟨e,he,Or.inr rfl⟩⟩

theorem Reaches.trim {K : List (X × X)} {B : Finset X} (d0 : Travel d) (h : Reaches B A K)
    (bu : B ⊆ U) (ku : nodes K ⊆ U) :
    ∃ L, Reaches B A L ∧ weight d L ≤ weight d K ∧ L.length + B.card ≤ U.card := by
  by_cases ab : A ⊆ B
  · exact ⟨[],fun _ hp _ _ hz => hp _ (ab hz),d0.nonneg K,
      by simpa using Finset.card_le_card bu⟩
  have cross : ∃ e ∈ K, ¬ (e.1 ∈ B ↔ e.2 ∈ B) := by
    by_contra! hn
    exact ab (fun _ hz => h (· ∈ B) (fun _ hb => hb) hn _ hz)
  obtain ⟨e,he,diff⟩ := cross
  obtain ⟨v,vout,vin,e1,e2,more⟩ : ∃ v ∉ B, v ∈ U ∧
      e.1 ∈ insert v B ∧ e.2 ∈ insert v B ∧ ∀ P : X → Prop,
      (∀ z ∈ B, P z) → (P e.1 ↔ P e.2) → P v := by
    by_cases hx : e.1 ∈ B
    · exact ⟨e.2,fun hy => diff (iff_of_true hx hy),ku (touches _ he).2,
        Finset.mem_insert_of_mem hx,Finset.mem_insert_self _ _,fun _ hp eq => eq.mp (hp _ hx)⟩
    · have hy : e.2 ∈ B := by_contra fun hn => diff (iff_of_false hx hn)
      exact ⟨e.1,hx,ku (touches _ he).1,Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem hy,fun _ hp eq => eq.mpr (hp _ hy)⟩
  have perm := List.perm_cons_erase he
  have shorter : (K.erase e).length < K.length := by
    have q := perm.length_eq
    simp only [List.length_cons] at q
    omega
  have sub : nodes (K.erase e) ⊆ U := by
    intro i hi
    obtain ⟨f,hf,eq⟩ := mem_nodes.mp hi
    exact ku (mem_nodes.mpr ⟨f,perm.mem_iff.mpr (List.mem_cons_of_mem _ hf),eq⟩)
  have next : Reaches (insert v B) A (K.erase e) := by
    intro P hp hm
    apply h P (fun z hz => hp _ (Finset.mem_insert_of_mem hz))
    intro f hf
    rcases List.mem_cons.mp (perm.mem_iff.mp hf) with eq|u
    · rw [eq]
      exact iff_of_true (hp _ e1) (hp _ e2)
    · exact hm f u
  obtain ⟨L,g,w,b⟩ := Reaches.trim d0 next (Finset.insert_subset vin bu) sub
  refine ⟨e::L,?_,?_,?_⟩
  · intro P hp hm
    refine g P ?_ (fun f hf => hm f (List.mem_cons_of_mem _ hf))
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact more P hp (hm e List.mem_cons_self)
    · exact hp _ hx
  · rw [weight_perm d perm,weight_cons,weight_cons]
    exact add_le_add le_rfl w
  · rw [Finset.card_insert_of_notMem vout] at b
    rw [List.length_cons]
    omega
termination_by K.length

theorem Network.span (d0 : Travel d) (h : Network A K) (ha : 2 ≤ A.card) :
    ∃ L, Network A L ∧ weight d L ≤ weight d K ∧ L.length + 1 ≤ (nodes K).card := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have sub : {x} ⊆ nodes K := Finset.singleton_subset_iff.mpr (mem_nodes.mpr (h.in_nodes ha hx))
  have reach : Reaches {x} A K := fun P hp he y hy =>
    (h _ hx _ hy P he).mp (hp _ (Finset.mem_singleton_self _))
  obtain ⟨L,g,w,b⟩ := reach.trim d0 sub (Finset.Subset.refl _)
  exact ⟨L,g.single,w,by simpa using b⟩

end Oct.Marked
