import MarkedEdgeLimit

/-!
Exposed sides at the limit. A continuous straight lift can hit the
boundary at an interior parameter approached by interior points only
at a label. An affine segment between boundary labels need not have
this property at its endpoints.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Pressure Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y : T.Pt} {γ : ℝ → T.Pt} {t : ℝ}

omit [Finite V] in
theorem on_exposed_side (free : ∀ i, x ≠ T.atLabel i) (out : ¬ T.Interior x) :
    ∃ i j, i ≠ j ∧ Number.Side T.faces i j ∧ x.val ∈ simplex {i,j} := by
  by_contra bad
  exact out ⟨free,fun i j ne s m => bad ⟨i,j,ne,s,m⟩⟩

theorem limit_wall (free : ∀ i, x ≠ T.atLabel i) (out : ¬ T.Interior x)
    (hp : Positive T.faces (Mesh.placement p)) :
    ∃ n : XY, n ≠ 0 ∧ ∀ᶠ y in 𝓝 x, 0 ≤ Lattice.dot n (T.coords p y - T.coords p x) := by
  obtain ⟨i,j,ne,s,m⟩ := on_exposed_side free out
  obtain ⟨u,w⟩ := side_wall hp ne s
  refine ⟨-u,neg_ne_zero.mpr w.ne,?_⟩
  filter_upwards [w.near x m free] with z k
  change 0 ≤ dot (-u) (T.coords p z - T.coords p x)
  rw [dot_neg,dot_sub',w.full x m]
  exact neg_nonneg.mpr (sub_nonpos.mpr k.1)

theorem limit_clear (h : Strand T p x y γ)
    (free : ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ i, γ s ≠ T.atLabel i)
    (inside : T.Interior x ∨ T.Interior y) (hp : Positive T.faces (Mesh.placement p)) :
    T.StraightEdge p x y γ := by
  refine ⟨h.start,h.finish,h.cont,h.line,?_⟩
  intro t ht
  refine ⟨free t ht,?_⟩
  intro i j ne side k
  obtain ⟨u,w⟩ := side_wall hp ne side
  let F := fun z => dot u (T.coords p z)
  let W : Set T.Pt := {z | z.val ∈ simplex {i,j}}
  have cl : IsClosed W := (closed_simplex _).preimage continuous_subtypeVal
  have line (v) (hv : v ∈ Set.Icc (0:ℝ) 1) : F (γ v) = (1-v)*F x + v*F y := by
    unfold F
    rw [h.line v hv,mix,dot_add',dot_smul',dot_smul']
  have whole : ∀ v ∈ Set.Icc (0:ℝ) 1, γ v ∈ W :=
    contact_propagates (F:=F) h.cont cl line ht k w.full
      (fun v hv hv' => w.near _ hv' (free v hv))
  rcases inside with a|b
  · exact a.2 i j ne side (show x ∈ W by rw [← h.start]; exact whole 0 ⟨le_rfl,zero_le_one⟩)
  · exact b.2 i j ne side (show y ∈ W by rw [← h.finish]; exact whole 1 ⟨zero_le_one,le_rfl⟩)

theorem contact_label (h : Strand T p x y γ) (hp : Positive T.faces (Mesh.placement p))
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (out : ¬ T.Interior (γ t))
    (accum : ∃ᶠ r in 𝓝 t, T.Interior (γ r)) : ∃ i, γ t = T.atLabel i := by
  by_contra! free
  obtain ⟨i,j,ne,s,m⟩ := on_exposed_side free out
  obtain ⟨u,w⟩ := side_wall hp ne s
  let F := fun z => dot u (T.coords p z)
  have c : ContinuousAt γ t := (h.cont t ⟨ht.1.le,ht.2.le⟩).continuousAt
    (Icc_mem_nhds ht.1 ht.2)
  have line (v) (hv : v ∈ Set.Icc (0:ℝ) 1) : F (γ v) = (1-v)*F x + v*F y := by
    unfold F
    rw [h.line v hv,mix,dot_add',dot_smul',dot_smul']
  have top := (line t ⟨ht.1.le,ht.2.le⟩).symm.trans (w.full _ m)
  have near := (c.eventually (w.near _ m free)).and (Icc_mem_nhds ht.1 ht.2)
  have eq : F x = F y := by
    apply affine_top top
    filter_upwards [near] with v k
    rw [← line v k.2]
    exact k.1.1
  obtain ⟨v,interior,k,hv⟩ := (accum.and_eventually near).exists
  apply interior.2 i j ne s
  apply k.2
  change F (γ v) = _
  rw [line v hv]
  rw [eq] at top ⊢
  linarith

theorem first_contact (h : Strand T p x y γ) (hp : Positive T.faces (Mesh.placement p))
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (out : ¬ T.Interior (γ t)) {a : ℝ} (ha : a < t)
    (prior : ∀ r ∈ Set.Ioo a t, T.Interior (γ r)) : ∃ i, γ t = T.atLabel i := by
  apply contact_label h hp ht out
  intro contra
  have e := contra.filter_mono (show 𝓝[<] t ≤ 𝓝 t from nhdsWithin_le_nhds)
  have l : ∀ᶠ r in 𝓝[<] t, a < r :=
    (eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,lo,hi⟩ := (e.and (l.and self_mem_nhdsWithin)).exists
  exact hr (prior r ⟨lo,hi⟩)

end Oct.Marked
