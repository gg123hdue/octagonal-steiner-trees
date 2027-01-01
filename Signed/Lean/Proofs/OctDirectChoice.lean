import OctDirectPrune

/-! Lexicographic minimization on arbitrary compact Hausdorff spaces.
All finite lists are competitors. Secondary minimization uses no
prior bound on the number of abstract types. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open scoped Classical
variable {X : Type*} {A : Finset X} {d c : X → X → ℝ}
  {K L : List (X × X)}

structure Chosen (d c : X → X → ℝ) (A : Finset X) (K : List (X × X)) : Prop where
  spans : Network A K
  primary : weight d K = steiner d A
  secondary : ∀ L, Network A L → weight d L = steiner d A → weight c K ≤ weight c L

theorem Chosen.dominates (h : Chosen d c A K) (g : Travel d)
    (l : Network A L) (low : weight d L ≤ weight d K) : weight c K ≤ weight c L :=
  h.secondary L l (le_antisymm (low.trans h.primary.le) (steiner_le g l))

theorem Chosen.transfer (h : Chosen d c A K) (g : Travel d) (j : Travel c)
    (l : Network A L) (s : Shortcut L K) : Chosen d c A L :=
  ⟨l,le_antisymm ((s d g).trans h.primary.le) (steiner_le g l),
    fun _ a b => (s c j).trans (h.secondary _ a b)⟩

theorem Chosen.all (h : Chosen d c A K) (eq : weight c K = weight d K)
    (bound : ∀ L, weight c L ≤ weight d L) (l : Network A L)
    (cost : weight d L = steiner d A) :
    Chosen d c A L ∧ weight c L = weight d L := by
  have le : weight c L ≤ weight c K := (bound L).trans (by rw [cost,eq,h.primary])
  exact ⟨⟨l,cost,fun _ a b => le.trans (h.secondary _ a b)⟩,
    le_antisymm (bound L) (by rw [cost,←h.primary,←eq];exact h.secondary L l cost)⟩

theorem compact_choice [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (g : Travel d) (j : Travel c)
    (gd : Continuous (fun z : X × X => d z.1 z.2))
    (gc : Continuous (fun z : X × X => c z.1 z.2))
    (ha : 2 ≤ A.card) :
    ∃ L, Chosen d c A L ∧ L.length ≤ 2*A.card-3 := by
  let n := 2*A.card-3
  let F := fun u : Fin n → X × X => weight d (List.ofFn u)
  let G := fun u : Fin n → X × X => weight c (List.ofFn u)
  let U := feasible A n ∩ {u | F u = steiner d A}
  have cf : Continuous F := continuous_weight gd
    (fun i (v : Fin n → X × X) => v i) (fun _ => continuous_apply _)
  have cg : Continuous G := continuous_weight gc
    (fun i (v : Fin n → X × X) => v i) (fun _ => continuous_apply _)
  have compact : IsCompact U :=
    ((closed_feasible A n).inter (isClosed_eq cf continuous_const)).isCompact
  have lift (W : List (X × X)) (w : Network A W) (p : weight d W = steiner d A) :
      ∃ u ∈ U, G u ≤ weight c W := by
    obtain ⟨u,h,s⟩ := w.fixed_all ha
    exact ⟨u,⟨h,le_antisymm ((s d g).trans p.le) (steiner_le g h)⟩,s c j⟩
  obtain ⟨K,h,hk,_⟩ := network_min g gd A
  obtain ⟨u,hu,_⟩ := lift K h hk
  obtain ⟨z,hz,best⟩ := compact.exists_isMinOn ⟨u,hu⟩ cg.continuousOn
  refine ⟨List.ofFn z,⟨hz.1,hz.2,?_⟩,by simp [n]⟩
  intro W w p
  obtain ⟨v,hv,c⟩ := lift W w p
  exact (best hv).trans c

end Oct.Marked

#print axioms Oct.Marked.compact_choice
#print axioms Oct.Marked.Chosen.all
