import OctGauge

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

/-- Maximize across a finite collection of compact spaces and keep
the first size where this value occurs. Empty sizes are allowed. -/
theorem first_max {P : ℕ → ℝ → Prop}
    (choice : ∀ k, (∃ d, P k d) → ∃ d, P k d ∧ ∀ e, P k e → e ≤ d)
    (n : ℕ) (somewhere : ∃ i ≤ n, ∃ x, P i x) :
    ∃ k ≤ n, ∃ d, P k d ∧
      (∀ i ≤ n, ∀ x, P i x → x ≤ d) ∧ (∀ i < k, ¬ P i d) := by
  induction n with
  | zero =>
    obtain ⟨i,le,w⟩ := somewhere
    have r : i = 0 := by omega
    subst i
    obtain ⟨d,hd,up⟩ := choice 0 w
    refine ⟨0,le_rfl,d,hd,?_,?_⟩
    · intro i hi
      have e : i = 0 := by omega
      exact e.symm ▸ up
    · intro i hi
      omega
  | succ n ih =>
    by_cases early : ∃ i ≤ n, ∃ x, P i x
    · obtain ⟨k,hk,d,hd,up,lo⟩ := ih early
      by_cases good : ∀ x, P (n+1) x → x ≤ d
      · refine ⟨k, by omega,d,hd,?_,lo⟩
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | h
        · exact good
        · exact up i (by omega)
      push Not at good
      obtain ⟨x,hx,gt⟩ := good
      obtain ⟨y,hy,top⟩ := choice (n+1) ⟨x,hx⟩
      have bigger := gt.trans_le (top x hx)
      refine ⟨n+1,le_rfl,y,hy,?_,?_⟩
      · intro i hi v hv
        rcases Nat.eq_or_lt_of_le hi with rfl | h
        · exact top v hv
        · exact (up i (by omega) v hv).trans bigger.le
      · intro i hi e
        exact bigger.not_ge (up i (by omega) _ e)
    · obtain ⟨j,hj,w⟩ := somewhere
      have en : j = n+1 := by
        by_contra no
        exact early ⟨j,by omega,w⟩
      subst j
      obtain ⟨d,hd,up⟩ := choice _ w
      refine ⟨n+1,le_rfl,d,hd,?_,?_⟩
      · intro i hi y hy
        rcases Nat.eq_or_lt_of_le hi with rfl | h
        · exact up y hy
        · exact (early ⟨i,by omega,y,hy⟩).elim
      · exact fun i hi e => early ⟨i,by omega,d,e⟩

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype M] [DecidableEq M] [Fintype J]

def Score (A : Tree M J) (D : Gauge M) (k : ℕ) (v : ℝ) : Prop :=
  ∃ T : Mesh (Space M k), ∃ p ∈ equal A T (marks M k) (marked M (Fin k)) Oct.alpha,
    D.value T (marks M k) p = v

theorem score_max (A : Tree M J) (D : Gauge M) (k : ℕ) (ne : ∃ d, Score A D k d) :
    ∃ d, Score A D k d ∧ ∀ e, Score A D k e → e ≤ d := by
  let _ := finite_mesh (V:=Space M k)
  obtain ⟨_,T,p,h,_⟩ := ne
  have f : (Set.univ : Set (Mesh (Space M k))).Finite := Set.finite_univ
  obtain ⟨U,_,q,g,top⟩ := choose_equal (A:=A) (a:=marks M k) (marked M (Fin k))
    Oct.alpha f (D.reward (marks M k)) ⟨T,Set.mem_univ _,p,h⟩
  refine ⟨_,⟨U,q,g,rfl⟩,?_⟩
  rintro _ ⟨W,r,j,rfl⟩
  rw [←D.goal,←D.goal]
  exact (top W (Set.mem_univ _) r j).1

theorem score_any [Fintype V] (D : Gauge M) (f : Frozen A T a p s l Y)
    (h : 1 ≤ Oct.alpha * plain T.faces (anchors T a) p) :
    ∃ k : ℕ, Fintype.card M + 1 + k = Fintype.card V ∧
      Score A D k (D.value T a p) := by
  obtain ⟨k,size,U,q,⟨e⟩⟩ := relabel_weak T a p
  refine ⟨k,size,U,q,⟨⟨s,l,_,e.frozen f⟩,?_⟩,D.rename e⟩
  change Oct.alpha * price (base U q) (marked M (Fin k)) = 1
  rw [←plain_eq]
  exact (congrArg (Oct.alpha * ·) e.bill).trans (f.bound.antisymm h)

end Oct.FixedType
