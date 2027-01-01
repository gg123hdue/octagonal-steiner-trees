import MotionConvex

/-! Planarity by a direct separator argument. For an active chord x--z, take
one minimizing point on every original mesh edge crossing the abstract
chord. The edge graph admits simultaneous strictly positive endpoint
weights. A single continuous barycentric sign test then separates the two
open boundary intervals; its full zero set lies on minimizing paths. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST
namespace Oct.Motion.Mesh.Cycle

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V} (c : T.Cycle)
  {x z : V} {P : T.Pt → Prop}

theorem vertex_partition {i : V} (hi : i ≠ x) (hj : i ≠ z) :
    c.inner x z i ∨ c.outer x z i := by
  have := c.inj.ne hi
  have := c.inj.ne hj
  unfold inner outer
  omega

theorem point_weights (lt : c.r x < c.r z) (h₁ : P (T.atLabel x)) (h₂ : P (T.atLabel z))
    (hpt : ∀ e ∈ c.edges x z, ∃ q, T.supported q e.1 e.2 ∧
      0 < q.val e.1 ∧ 0 < q.val e.2 ∧ P q) :
    ∃ w : V → ℝ, w x = 0 ∧ w z = 0 ∧ (∀ i, c.inner x z i → 0 < w i) ∧
      (∀ i, c.outer x z i → w i < 0) ∧
      (∀ i, i ≠ x → i ≠ z → w i ≠ 0) ∧ T.EdgeZeros P w := by
  classical
  let a (e : V × V) := if h : e ∈ c.edges x z then (hpt e h).choose else T.atLabel x
  have ha (e : V × V) (h : e ∈ c.edges x z) :
      T.supported (a e) e.1 e.2 ∧ 0 < (a e).val e.1 ∧ 0 < (a e).val e.2 ∧ P (a e) := by
    simpa [a,h] using (hpt e h).choose_spec
  obtain ⟨u,v,hu,hv,bal⟩ := positive_weights c.r (c.second x) c.inj (c.second_inj x)
    (fun e => (a e).val e.1) (fun e => (a e).val e.2) (c.edges x z)
    (c.monotone x z) (fun e h => ⟨(ha e h).2.1,(ha e h).2.2.1⟩)
  let w : V → ℝ := fun i =>
    if c.inner x z i then u i else if c.outer x z i then -v i else 0
  have win (i : V) (h : c.inner x z i) : w i = u i := by simp [w,h]
  have wout (i : V) (h : c.outer x z i) : w i = -v i := by
    have notin : ¬c.inner x z i := by unfold inner; unfold outer at h; omega
    simp [w,notin,h]
  have pos (i : V) (h : c.inner x z i) : 0 < w i := (hu i).trans_eq (win i h).symm
  have neg (i : V) (h : c.outer x z i) : w i < 0 := by rw [wout i h]; exact neg_neg_of_pos (hv i)
  have nz (i : V) (hi : i ≠ x) (hj : i ≠ z) : w i ≠ 0 :=
    (c.vertex_partition hi hj).elim (fun h => (pos i h).ne') (fun h => (neg i h).ne)
  have zero (i j : V) (e : (i,j) ∈ c.edges x z) : T.sweep w (a (i,j)) = 0 := by
    obtain ⟨hi,hj,_⟩ := c.in_edges.mp e
    have ne : i ≠ j := by rintro rfl; linarith [pos i hi, neg i hj]
    rw [supported_sweep (ha _ e).1 ne, win i hi, wout j hj, neg_mul, bal (i,j) e]
    exact add_neg_cancel _
  have pin (i : V) (h : 0 < w i) : c.inner x z i := by
    by_contra k
    unfold w at h
    rw [ite_eq_right k] at h
    split at h <;> linarith [hv i]
  have pout (i : V) (h : w i < 0) : c.outer x z i := by
    by_contra k
    unfold w at h
    rw [ite_eq_right k] at h
    split at h <;> linarith [hu i]
  refine ⟨w,by simp [w,inner,outer,lt.not_gt],by simp [w,inner,outer,lt.not_gt],pos,neg,nz,?_⟩
  intro i j edge hi hj
  by_cases h : w j = 0
  · have hP : P (T.atLabel j) := by
      by_cases a : j = x
      · exact a.symm ▸ h₁
      by_cases b : j = z
      · exact b.symm ▸ h₂
      exact (nz _ a b h).elim
    refine ⟨T.atLabel j,?_,?_,by rwa [T.sweep_label],hP⟩
    · intro k _ hk
      change dirac j k = 0
      simp [dirac,hk]
    · change 0 < dirac j j
      simp [dirac]
  have hneg := lt_of_le_of_ne hj (mul_ne_zero hi h)
  rcases mul_neg_iff.mp hneg with ⟨pi,nj⟩|⟨ni,pj⟩
  · have e := c.in_edges.mpr ⟨pin i pi,pout j nj,edge⟩
    obtain ⟨k,_,b,hp⟩ := ha _ e
    exact ⟨_,k,b,zero _ _ e,hp⟩
  · have e := c.in_edges.mpr ⟨pin j pj,pout i ni,swap_share edge⟩
    obtain ⟨k,b,_,hp⟩ := ha _ e
    exact ⟨a (j,i),fun l u v => k l v u,b,zero _ _ e,hp⟩

/-- Geodesic crossing, requiring only the first pair to be active. -/
theorem meet (n : ℕ) (p : V → XY) (hp : Positive T.faces (placement p)) {y w : V}
    (a : c.r x < c.r y) (b : c.r y < c.r z) (d : c.r z < c.r w)
    (h : bottle (T.delta n p) x z = T.delta n p x z) :
    ∃ q, T.between n p (T.atLabel x) (T.atLabel z) q ∧
      T.between n p (T.atLabel y) (T.atLabel w) q := by
  let s := T.surface n p hp
  let R := T.between n p (T.atLabel x) (T.atLabel z)
  have ne : x ≠ z := fun e => (a.trans b).ne (congrArg c.r e)
  have h₁ : R (T.atLabel x) := by
    unfold R between
    rw [(T.rho_zero n p hp _ _).mpr rfl, zero_add]
  have h₂ : R (T.atLabel z) := by
    unfold R between
    rw [(T.rho_zero n p hp (T.atLabel z) _).mpr rfl, add_zero]
  have clean : ∀ k, R (T.atLabel k) → k = x ∨ k = z := by
    intro k e
    exact ((s.clear_if_active h) k e).imp (fun t => s.inj t) (fun t => s.inj t)
  have edge : ∀ e ∈ c.edges x z, ∃ q, T.supported q e.1 e.2 ∧
      0 < q.val e.1 ∧ 0 < q.val e.2 ∧ R q := by
    rintro ⟨i,j⟩ e
    obtain ⟨q,on',k⟩ := c.forced_point n p e
    obtain ⟨⟨xi,iz⟩,out,_⟩ := c.in_edges.mp e
    have qi : q ≠ T.atLabel i := by
      intro eq
      rcases clean i (eq ▸ on') with h|h <;> subst i <;> omega
    have qj : q ≠ T.atLabel j := by
      intro eq
      unfold outer at out
      rcases clean j (eq ▸ on') with h|h <;> subst j <;> omega
    have pos := nonzero_ends k qi qj
    exact ⟨q,k,pos.1,pos.2,on'⟩
  obtain ⟨f,_,_,pos,neg,nz,zeros⟩ := c.point_weights (a.trans b) h₁ h₂ edge
  obtain ⟨q,on',zero⟩ := T.sweep_zero n p f y w (pos y ⟨a,b⟩) (neg w (Or.inr d))
  exact ⟨q,all_zeros (T.between_convex n p hp ne h) h₁ h₂ ne nz zeros zero,on'⟩

theorem no_interlace (n : ℕ) (p : V → XY) (hp : Positive T.faces (placement p)) {y w : V}
    (a : c.r x < c.r y) (b : c.r y < c.r z) (d : c.r z < c.r w)
    (h : bottle (T.delta n p) x z = T.delta n p x z)
    (k : bottle (T.delta n p) y w = T.delta n p y w) : False := by
  obtain ⟨q,xz,yw⟩ := c.meet n p hp a b d h
  have ne {i j : V} (t : c.r i < c.r j) : i ≠ j := fun e => t.ne (congrArg c.r e)
  exact (T.surface n p hp).disjoint (m := q) (ne (a.trans b)) (ne (b.trans d))
    (ne a) (ne ((a.trans b).trans d)) (ne b).symm (ne d) h k xz yw

end Oct.Motion.Mesh.Cycle
