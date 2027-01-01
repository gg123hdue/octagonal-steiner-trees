import OctGaugeMax

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype M] [DecidableEq M] [Fintype J] {D : Gauge M} {k : ℕ} {d : ℝ}

structure Best (A : Tree M J) (D : Gauge M) (k : ℕ) (d : ℝ) : Prop where
  found : Score A D k d
  top : ∀ i ≤ k, ∀ x, Score A D i x → x ≤ d
  first : ∀ i < k, ¬ Score A D i d

theorem best [Fintype V] (D : Gauge M) (f : Frozen A T a p s l Y)
    (h : 1 ≤ Oct.alpha * plain T.faces (anchors T a) p) :
    ∃ k d, Best A D k d ∧ D.value T a p ≤ d ∧ Fintype.card M + 1 + k ≤ Fintype.card V := by
  obtain ⟨n,card,hs⟩ := score_any D f h
  obtain ⟨k,hk,d,hd,up,lo⟩ := first_max (score_max A D) n ⟨n,le_rfl,_,hs⟩
  exact ⟨k,d,⟨hd,fun i hi => up i (hi.trans hk),lo⟩,up n le_rfl _ hs,by omega⟩

theorem Best.fewer [Fintype V] (h : Best A D k d)
    (size : Fintype.card V < Fintype.card M + 1 + k)
    (f : Frozen A T a p s l Y) (level : 1 ≤ Oct.alpha * plain T.faces (anchors T a) p) :
    D.value T a p < d := by
  obtain ⟨i,c,e⟩ := score_any D f level
  refine (h.top i (by omega) _ e).lt_of_ne ?_
  exact fun eq => h.first i (by omega) (eq ▸ e)

theorem Best.minimal [Fintype V] (h : Best A D k d)
    (size : Fintype.card V = Fintype.card M + 1 + k)
    (iv : D.value T a p = d) : ¬ Leaner A T a p s l := by
  rintro ⟨W,dc,ft,U,b,q,Z,less,f,pos,gap,intr,bott⟩
  have lower : D.value T a p ≤ D.value U b q := by
    apply D.mono pos intr
    intro i j
    have eq := bott i j
    rw [bott_idx,bott_idx] at eq
    exact eq
  rw [iv] at lower
  exact (h.fewer (less.trans_eq size) f gap).not_ge lower

theorem Best.here (h : Best A D k d) :
    ∃ T ∈ (Set.univ : Set (Mesh (Space M k))),
      ∃ p ∈ equal A T (marks M k) (marked M (Fin k)) Oct.alpha,
        (D.reward (marks M k) T).goal p = d := by
  obtain ⟨T,p,f,r⟩ := h.found
  exact ⟨T,Set.mem_univ _,p,f,D.goal.trans r⟩

theorem Best.upper (h : Best A D k d) :
    ∀ T ∈ (Set.univ : Set (Mesh (Space M k))),
      ∀ p ∈ equal A T (marks M k) (marked M (Fin k)) Oct.alpha,
        (D.reward (marks M k) T).goal p ≤ d := by
  intro T _ p f
  rw [D.goal]
  exact h.top k le_rfl _ ⟨T,p,f,rfl⟩

end Oct.FixedType
