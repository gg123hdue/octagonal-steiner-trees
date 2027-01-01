import MarkedView

/-!
A lifted triangle is probed by its homothetic bases. The farthest visible
base exists by compactness. Unless it is the full base, its open part
must contain a label.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y z : T.Pt} {a b : ℝ → T.Pt} {t : ℝ}

omit [Finite V] in
theorem View.expand (h : View T p (a t) (b t))
    (u : ContinuousOn a (Set.Icc (0:ℝ) 1)) (v : ContinuousOn b (Set.Icc (0:ℝ) 1))
    (lo : 0 ≤ t) (hi : t < 1) :
    ∃ s ∈ Set.Ioc t 1, Sight T p (a s) (b s) := by
  have c : ContinuousOn (fun t => (a t,b t)) (Set.Icc (0:ℝ) 1) := u.prodMk v
  have near := eventually_nhdsWithin_iff.mp ((c t ⟨lo,hi.le⟩).eventually h)
  have next := (near.and (Iio_mem_nhds hi)).filter_mono (show 𝓝[>] t ≤ 𝓝 t from nhdsWithin_le_nhds)
  obtain ⟨s,⟨w,l⟩,r⟩ := (next.and self_mem_nhdsWithin).exists
  have lt : t<s := r
  have gt : s<1 := l
  exact ⟨s,⟨lt,gt.le⟩,w ⟨lo.trans lt.le,gt.le⟩⟩

theorem radial_seed (hp : Positive T.faces (Mesh.placement p))
    (free : ∀ i, z ≠ T.atLabel i) (u : Strand T p z x a) (v : Strand T p z y b) :
    ∃ s ∈ Set.Ioc (0:ℝ) 1, Sight T p (a s) (b s) := by
  have h : View T p (a 0) (b 0) := by rw [u.start,v.start];exact local_view hp free
  exact h.expand u.cont v.cont le_rfl zero_lt_one

theorem farthest_base (hp : Positive T.faces (Mesh.placement p))
    (u : Strand T p z x a) (v : Strand T p z y b)
    (seed : ∃ s ∈ Set.Ioc (0:ℝ) 1, Sight T p (a s) (b s)) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, Sight T p (a t) (b t) ∧
      ∀ s ∈ Set.Ioc t 1, ¬Sight T p (a s) (b s) := by
  let B : Set ℝ := Set.Icc 0 1 ∩ {s | Sight T p (a s) (b s)}
  have c : ContinuousOn (fun t => (a t,b t)) (Set.Icc (0:ℝ) 1) := u.cont.prodMk v.cont
  have closed : IsClosed B := c.preimage_isClosed_of_isClosed isClosed_Icc (sight_closed hp)
  have k : IsCompact B := isCompact_Icc.of_isClosed_subset closed Set.inter_subset_left
  obtain ⟨r,hr,m⟩ := seed
  have ok : r ∈ B := ⟨⟨hr.1.le,hr.2⟩,m⟩
  obtain ⟨t,⟨ht,s⟩,top⟩ := k.exists_isMaxOn ⟨r,ok⟩ continuous_id.continuousOn
  refine ⟨t,⟨hr.1.trans_le (top ok),ht.2⟩,s,?_⟩
  exact fun w hw e => hw.1.not_ge (top (show w ∈ B from ⟨⟨ht.1.trans hw.1.le,hw.2⟩,e⟩))

theorem base_or_label (hp : Positive T.faces (Mesh.placement p))
    (u : T.StraightEdge p z x a) (v : T.StraightEdge p z y b)
    (seed : ∃ s ∈ Set.Ioc (0:ℝ) 1, Sight T p (a s) (b s)) :
    Sight T p x y ∨
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ γ, Strand T p (a t) (b t) γ ∧
      ∃ r ∈ Set.Ioo (0:ℝ) 1, ∃ i, γ r = T.atLabel i := by
  have ua : Strand T p z x a := ⟨u.start,u.finish,u.cont,u.line⟩
  have vb : Strand T p z y b := ⟨v.start,v.finish,v.cont,v.line⟩
  obtain ⟨t,⟨lo,hi⟩,k,w⟩ := farthest_base hp ua vb seed
  rcases hi.eq_or_lt with eq|lt
  · rw [eq,u.finish,v.finish] at k
    exact Or.inl k
  obtain ⟨γ,g⟩ := k
  refine Or.inr ⟨t,⟨lo,lt⟩,γ,g,?_⟩
  by_contra! free
  have l := u.clear t ⟨lo,lt⟩
  have r := v.clear t ⟨lo,lt⟩
  have e := limit_clear g free (Or.inl l) hp
  have h := view_endpoints hp e l.1 r.1
  obtain ⟨s,hs,q⟩ := h.expand u.cont v.cont lo.le lt
  exact w s hs q

end Oct.Marked
