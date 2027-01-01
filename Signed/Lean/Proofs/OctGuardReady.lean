import OctGuardMax
import OctGuardStop
import MarkedFrozenSeparate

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

variable [Fintype M] [Fintype J] [Fintype V]

omit [Fintype V] in
theorem separate_nodes (u : Separate A T a p s l Y) (j : J) (i : Option M) :
    Y (joint j) ≠ Y (leaf i) := by
  have c := u.forks j i
  rw [←u.toFixed.placed] at c
  intro e
  change Y (some (.inr j)) = Y (leaf i) at e
  rw [e] at c
  exact c.ne ((T.polygon.travel (dev p)).refl _).symm

theorem visit_live (many : 6 ≤ Fintype.card M) (f : Frozen A T a p s l Y)
    (high : 1 ≤ Oct.alpha * plain T.faces (anchors T a) p)
    (pos : Positive T.faces (dev p)) (tips : Tips A l) :
    Live A T p l Y :=
  f.selected_live pos high many (separate_nodes (frozen_separate f high tips))

variable [DecidableEq M] {k : ℕ} {d : ℝ} {many : 6 ≤ Fintype.card M}

theorem Visit.highest (r : Visit A k) (many : 6 ≤ Fintype.card M) :
    ∃ d, Max A many k d := by
  obtain ⟨T,p,s,l,Y,f,h,pos,tips⟩ := r
  have z := visit_live many f h pos tips
  have entry : (p,(l,s),Y) ∈ states A T (marks M k) := f
  refine Barrier.highest many pos ⟨⟨_,diagrams_completion (diagram_of_live entry h z),rfl⟩,?_⟩
  change Oct.alpha * price (base T p) (marked M (Fin k)) = 1
  rw [←plain_eq]
  exact f.bound.antisymm h

theorem Max.here (h : Max A many k d) :
    ∃ T ∈ (Set.univ : Set (Mesh (Space M k))), ∃ w ∈ completion A T (marks M k),
      Oct.alpha * price (base T w.1) (marked M (Fin k)) = 1 ∧
      (reward many k T).goal w.1 = d := by
  obtain ⟨T,_,⟨⟨w,f,rfl⟩,eq⟩,u⟩ := h.got
  exact ⟨T,Set.mem_univ _,w,f,eq,u⟩

theorem Max.upper (h : Max A many k d) :
    ∀ T ∈ (Set.univ : Set (Mesh (Space M k))), ∀ w ∈ completion A T (marks M k),
      Oct.alpha * price (base T w.1) (marked M (Fin k)) = 1 →
      (reward many k T).goal w.1 ≤ d :=
  fun T _ w f eq => h.top T w.1 ⟨⟨w,f,rfl⟩,eq⟩

theorem Max.protect (h : Max A many k d) (nc : NoCollision (Fintype.card M))
    {T : Mesh (Space M k)} {w : FixedState M J T}
    (u : w ∈ completion A T (marks M k))
    (eq : Oct.alpha * price (base T w.1) (marked M (Fin k)) = 1)
    (r : (reward many k T).goal w.1 = d) :
    Separate A T (marks M k) w.1 w.2.1.2 w.2.1.1 w.2.2 := by
  rw [←plain_eq] at eq
  exact protected_of_guard nc u eq.ge (guarded (h.pos.trans_eq r.symm))

end Oct.FixedType.Barrier