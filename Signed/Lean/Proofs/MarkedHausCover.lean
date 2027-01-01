import MarkedHausAccess

/-! The price of reaching finitely many sites through a countable
open cover of a connected set. No compactness is needed. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Marked.Haus
open MeasureTheory Metric Finset
open scoped ENNReal NNReal

variable {X : Type*} {U : ℕ → Set X} {B F : Finset ℕ} {r x y : X}
    {s : Finset X} {K : List (X × X)}

structure Visited (U : ℕ → Set X) (r : X) (s : Finset X) (B : Finset ℕ)
    (K : List (X × X)) : Prop where
  sites : ∀ z ∈ s, Linked K r z
  cells : ∀ i ∈ B, ∃ z ∈ U i, Linked K r z

theorem Visited.extend (h : Visited U r s B K) (y z : X) :
    Visited U r s B ((y,z)::K) := by
  refine ⟨fun q hq => (h.sites q hq).mono fun _ e => List.mem_cons_of_mem _ e,?_⟩
  intro i hi
  obtain ⟨t,ht,k⟩ := h.cells i hi
  exact ⟨_,ht,k.mono fun _ e => List.mem_cons_of_mem _ e⟩

theorem append_link (k : Linked K r x) (y : X) : Linked ((x,y)::K) r y :=
  (k.mono fun _ e => List.mem_cons_of_mem _ e).trans (linked_edge List.mem_cons_self)

variable [MetricSpace X] {δ : ℝ≥0∞}

theorem trip : Travel (dist : X → X → ℝ) :=
  ⟨dist_self,dist_comm,fun _ _ => dist_nonneg,dist_triangle⟩

def bill (U : ℕ → Set X) (B : Finset ℕ) (s : Finset X) (δ : ℝ≥0∞) :=
  (∑ i ∈ B, ediam (U i)) + s.card • δ

def paid (K : List (X × X)) := ENNReal.ofReal (weight dist K)

theorem paid_step (x y : X) (K : List (X × X)) :
    paid ((x,y)::K) = edist x y + paid K := by
  rw [paid,weight_cons,edist_dist,ENNReal.ofReal_add dist_nonneg (trip.nonneg K)]
  rfl

theorem Access.connect (h : Access U B r F x) (d : ∀ i, ediam (U i) ≤ δ)
    (v : Visited U r s B K) (p : paid K ≤ bill U B s δ) :
    ∃ L, Visited U r s F L ∧ Linked L r x ∧ paid L ≤ bill U F s δ + δ := by
  induction h with
  | root => exact ⟨K,v,fun _ _ => Iff.rfl,p.trans (le_add_of_nonneg_right bot_le)⟩
  | @old y i a b =>
    obtain ⟨z,e,k⟩ := v.cells i a
    refine ⟨_,v.extend z y,append_link k y,?_⟩
    rw [paid_step,add_comm]
    exact add_le_add p ((edist_le_ediam_of_mem e b).trans (d i))
  | @step F x y h i new a b ih =>
    obtain ⟨L,u,k,q⟩ := ih
    have t := append_link k y
    have g := u.extend x y
    refine ⟨_,⟨g.sites,?_⟩,t,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hh
      · exact ⟨_,b,t⟩
      exact g.cells j hh
    · rw [paid_step,bill,sum_insert new,add_assoc,add_assoc]
      rw [bill,add_assoc] at q
      exact add_le_add (edist_le_ediam_of_mem a b) q

theorem span_cover {C : Set X} (h : IsConnected C)
    (o : ∀ i, IsOpen (U i)) (c : C ⊆ ⋃ i, U i)
    (d : ∀ i, ediam (U i) ≤ δ) (hr : r ∈ C) (sub : ↑s ⊆ C) :
    ∃ B K, Visited U r s B K ∧ paid K ≤ bill U B s δ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅,[],⟨by simp,by simp⟩,by simp [paid,bill,weight_nil]⟩
  | @insert x s new ih =>
    obtain ⟨B,K,v,p⟩ := ih (fun _ a => sub (mem_insert_of_mem a))
    obtain ⟨F,a⟩ := available h.isPreconnected o c hr (sub (mem_insert_self x s)) B
    obtain ⟨L,g,k,q⟩ := a.connect d v p
    refine ⟨F,L,⟨?_,g.cells⟩,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|hd
      · exact k
      exact g.sites z hd
    rw [bill,card_insert_of_notMem new,add_smul,one_smul,← add_assoc]
    exact q

theorem open_bound {C : Set X} (h : IsConnected C)
    (o : ∀ i, IsOpen (U i)) (c : C ⊆ ⋃ i, U i)
    (d : ∀ i, ediam (U i) ≤ δ) (sub : ↑s ⊆ C) :
    ENNReal.ofReal (steiner dist s) ≤ (∑' i, ediam (U i)) + s.card • δ := by
  obtain ⟨r,hr⟩ := h.nonempty
  obtain ⟨B,K,v,p⟩ := span_cover h o c d hr sub
  have k : Network s K := fun _ a _ b => (v.sites _ a).symm.trans (v.sites _ b)
  exact (ENNReal.ofReal_le_ofReal (steiner_le trip k)).trans
    (p.trans (add_le_add (sum_le_tsum B) le_rfl))

end Oct.Marked.Haus
