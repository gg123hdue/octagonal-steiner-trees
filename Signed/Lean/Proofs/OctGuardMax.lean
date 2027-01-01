import OctGuardValue

/-! Separation of marked fibres at a fixed signed tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType.Barrier
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype M] [Fintype J] [Fintype V] [DecidableEq M] {k : ℕ}

def Visit (A : Tree M J) (k : ℕ) :=
  ∃ (T : Mesh (Space M k)) (p : Space M k → XY) (s : ℝ) (l : M ⊕ J → ℝ)
    (Y : Node M J → T.Pt), Frozen A T (marks M k) p s l Y ∧
    1 ≤ Oct.alpha * plain T.faces (anchors T (marks M k)) p ∧
    Positive T.faces (dev p) ∧ Tips A l

theorem visit (f : Frozen A T a p s l Y)
    (h : 1 ≤ Oct.alpha * plain T.faces (anchors T a) p)
    (pos : Positive T.faces (dev p)) (tips : Tips A l) :
    ∃ k, Fintype.card M + 1 + k = Fintype.card V ∧ Visit A k := by
  obtain ⟨k,size,U,q,⟨e⟩⟩ := relabel_weak T a p
  refine ⟨k,size,U,q,s,l,_,e.frozen f,?_,e.positive T.polygon pos,tips⟩
  rwa [e.bill]

def pool (A : Tree M J) (k : ℕ) (T : Mesh (Space M k)) : Set (Space M k → XY) :=
  Prod.fst '' completion A T (marks M k) ∩
    {p | Oct.alpha * price (base T p) (marked M (Fin k)) = 1}

theorem pool_compact (A : Tree M J) (k : ℕ) (T : Mesh (Space M k)) :
    IsCompact (pool A k T) :=
  ((completion_compact A T (marks M k)).image continuous_fst).inter_right
    (isClosed_eq (continuous_const.mul (price_cont T (marked M (Fin k)))) continuous_const)

structure Max (A : Tree M J) (many : 6 ≤ Fintype.card M) (k : ℕ) (d : ℝ) : Prop where
  pos : 0 < d
  got : ∃ T : Mesh (Space M k), ∃ p ∈ pool A k T, (reward many k T).goal p = d
  top : ∀ T : Mesh (Space M k), ∀ p ∈ pool A k T, (reward many k T).goal p ≤ d

theorem highest {T : Mesh (Space M k)} {p : Space M k → XY}
    (many : 6 ≤ Fintype.card M) (pos : Positive T.faces (dev p))
    (h : p ∈ pool A k T) : ∃ d, Max A many k d := by
  let _ := finite_mesh (V:=Space M k)
  have f : (Set.univ : Set (Mesh (Space M k))).Finite := Set.finite_univ
  obtain ⟨U,_,q,u,hi⟩ := choose_max f (fun T _ => pool_compact A k T)
    ⟨T,Set.mem_univ _,p,h⟩ (fun T => (reward many k T).goal)
    (fun T _ => (reward many k T).cont.continuousOn)
  exact ⟨_,(reward_pos many pos).trans_le (hi _ (Set.mem_univ _) _ h).1,
    ⟨U,q,u,rfl⟩,fun W r w => (hi W (Set.mem_univ _) r w).1⟩

end Oct.FixedType.Barrier