import MarkedMinimum
import MarkedLift

/-!
Identify the network minimum with the ordinary finite-tree minimum using
the same tree predicate as the MST layer. Transfer any positive-disk bound
back to a terminal-clear straight drawing with no diagram data as input.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {X : Type*} [DecidableEq X] {d : X → X → ℝ} {A : Finset X} {c : ℝ}

theorem tree_network (h : MST.TreeCost d A c) : ∃ K, Network A K ∧ weight d K = c := by
  induction h with
  | nil => exact ⟨[],by simp [Network],rfl⟩
  | point a => exact ⟨[],by simp [Network,linked_nil],rfl⟩
  | @edge s x y w _ _ hy ih =>
    obtain ⟨K,g,b⟩ := ih
    have all (z : X) (hz : z ∈ insert x s) : Linked ((x,y)::K) z y := by
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact linked_edge List.mem_cons_self
      · exact (g _ h _ hy).mono fun _ he => List.mem_cons_of_mem _ he
    exact ⟨_,fun i hi j hj => (all i hi).trans (all j hj).symm,by rw [weight_cons,b]⟩

theorem Reaches.advance {K : List (X × X)} {B : Finset X} {w : ℝ}
    (g : Travel d) (reach : Reaches B A K) (t : MST.TreeCost d B w) :
    ∃ U c, A ⊆ U ∧ MST.TreeCost d U c ∧ c ≤ weight d K + w ∧ U.card ≤ K.length + B.card := by
  by_cases sub : A ⊆ B
  · exact ⟨_,_,sub,t,le_add_of_nonneg_left (g.nonneg K),Nat.le_add_left _ _⟩
  have cross : ∃ e ∈ K, ¬ (e.1 ∈ B ↔ e.2 ∈ B) := by
    by_contra! hn
    exact sub (fun _ hz => reach (· ∈ B) (fun _ hb => hb) hn _ hz)
  obtain ⟨e,he,diff⟩ := cross
  obtain ⟨x,hx,first,last,edge⟩ : ∃ x ∉ B,
      e.1 ∈ insert x B ∧ e.2 ∈ insert x B ∧ MST.TreeCost d (insert x B) (d e.1 e.2+w) := by
    by_cases h : e.1 ∈ B
    · have k : e.2 ∉ B := fun z => diff (iff_of_true h z)
      exact ⟨_,k,Finset.mem_insert_of_mem h,Finset.mem_insert_self _ _,
        by rw [g.sym];exact .edge t k h⟩
    · have k : e.2 ∈ B := by_contra fun z => diff (iff_of_false h z)
      exact ⟨_,h,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem k,.edge t h k⟩
  have perm := List.perm_cons_erase he
  have len := perm.length_eq
  rw [List.length_cons] at len
  have shorter : (K.erase e).length < K.length := by omega
  have more : Reaches (insert x B) A (K.erase e) := by
    intro P hp hm
    apply reach P (fun z hz => hp _ (Finset.mem_insert_of_mem hz))
    intro f hf
    rcases List.mem_cons.mp (perm.mem_iff.mp hf) with eq|u
    · rw [eq]
      exact iff_of_true (hp _ first) (hp _ last)
    · exact hm _ u
  obtain ⟨U,c,a,r,wc,count⟩ := Reaches.advance g more edge
  refine ⟨U,c,a,r,?_,?_⟩
  · rw [weight_perm d perm,weight_cons]
    linarith
  · rw [Finset.card_insert_of_notMem hx] at count
    omega
termination_by K.length

theorem steiner_tree [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (g : Travel d) (cont : Continuous (fun z : X × X => d z.1 z.2)) (A : Finset X) :
    ∃ U, A ⊆ U ∧ MST.TreeCost d U (steiner d A) ∧ (U \ A).card ≤ A.card-2 := by
  obtain ⟨K,join,w,len⟩ := network_min g cont A
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · have he : K=[] := List.length_eq_zero_iff.mp (by simpa using len)
    rw [← w,he]
    exact ⟨∅,Finset.Subset.refl _,.nil,by simp⟩
  have h : Reaches {x} A K := fun P hp hm y hy =>
    (join _ hx _ hy P hm).mp (hp _ (Finset.mem_singleton_self _))
  obtain ⟨U,c,sub,tree,cost,count⟩ := h.advance g (.point x)
  obtain ⟨L,r,eq⟩ := tree_network tree
  have n : Network A L := fun _ hi _ hj => r _ (sub hi) _ (sub hj)
  rw [w,add_zero] at cost
  have ec := le_antisymm cost ((steiner_le g n).trans_eq eq)
  refine ⟨U,sub,ec ▸ tree,?_⟩
  rw [Finset.card_sdiff_of_subset sub]
  rw [Finset.card_singleton] at count
  have pos := Finset.card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  omega

open scoped Classical
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {D : Complex V}
  {f : I → Plane} {p : V → Plane} {m : I → Label D} {L : List (Point D × Point D)}
  {P : List Plane} {K : List (Plane × Plane)}

theorem Comparison.steiner_le (h : Comparison f c D p m L) (s : Finset I) :
    steiner (pathDist D p) ((s.image m).image (asPoint D)) ≤ c := by
  have hit : Network ((s.image m).image (asPoint D)) L := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact h.connected i j
  exact (Oct.Marked.steiner_le (h.polygon.travel p) hit).trans_eq h.cost

theorem Straight.bound [Finite I] (h : Straight f P K) (root : I)
    {α : ℝ} (ha : 0 ≤ α)
    (disk : ∀ (T : Complex (Copy (Nodes I))) (q : Copy (Nodes I) → Plane), Polygon T →
       Positive T q → ∀ B : Finset (Label T), α * MST.price (labelDist T q) B ≤
          steiner (pathDist T q) (B.image (asPoint T))) (s : Finset I) :
    α * MST.price (planeDist f) s ≤ weight dist K := by
  obtain ⟨T,q,j,W,g⟩ := h.lift root
  exact (mul_le_mul_of_nonneg_left (g.price s) ha).trans
    ((disk T q g.polygon g.positive (s.image j)).trans (g.steiner_le s))

end Oct.Marked
