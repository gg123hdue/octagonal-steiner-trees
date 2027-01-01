import MarkedWedge

/-! The first scale where transverse visibility or label avoidance could
fail. The definition uses the initial interval, with no monotonicity
assumption about larger scales. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Filter
open scoped Topology

theorem first_scale {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0:ℝ), P t) :
    ∃ r ∈ Set.Ioc (0:ℝ) 1, (∀ t ∈ Set.Ioo (0:ℝ) r, P t) ∧
      (r < 1 → ¬ ∀ᶠ t in 𝓝 r, P t) := by
  let E := {s : ℝ | s ≤ 1 ∧ ∀ t ∈ Set.Ioo (0:ℝ) s, P t}
  obtain ⟨δ,pos,u⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  have seed : min δ 1 ∈ E := by
    refine ⟨min_le_right _ _,?_⟩
    intro t ht
    apply u _ ht.1
    rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact (lt_min_iff.mp ht.2).1
  have non : E.Nonempty := ⟨_,seed⟩
  have bound : ∀ s ∈ E, s ≤ 1 := fun _ k => k.1
  have bd : BddAbove E := ⟨1,fun _ k => bound _ k⟩
  let r := sSup E
  have prior (t) (ht : t ∈ Set.Ioo (0:ℝ) r) : P t := by
    obtain ⟨s,k,l⟩ := exists_lt_of_lt_csSup non ht.2
    exact k.2 _ ⟨ht.1,l⟩
  have lo : 0 < r := (lt_min pos zero_lt_one).trans_le (le_csSup bd seed)
  refine ⟨r,⟨lo,csSup_le non (fun _ k => bound _ k)⟩,prior,?_⟩
  intro hi step
  obtain ⟨e,ep,g⟩ := Metric.eventually_nhds_iff.mp step
  obtain ⟨s,l,w⟩ := exists_between (lt_min hi (lt_add_of_pos_right r ep))
  have ext : s ∈ E := by
    refine ⟨(lt_min_iff.mp w).1.le,?_⟩
    intro t ht
    rcases lt_or_ge t r with c|c
    · exact prior _ ⟨ht.1,c⟩
    apply g
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr c)]
    exact sub_lt_iff_lt_add'.mpr (ht.2.trans (lt_min_iff.mp w).2)
  exact l.not_ge (le_csSup bd ext)

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y z : T.Pt} {a b γ : ℝ → T.Pt} {t r : ℝ}

def CleanBase (T : Mesh V) (p : V → XY) (x y : T.Pt) : Prop :=
  Sight T p x y ∧ Bare T p x y

theorem RadialData.extend (h : RadialData T p z x y a b) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (g : Strand T p (a t) (b t) γ)
    (free : ∀ r ∈ Set.Ioo (0:ℝ) 1, ∀ i, γ r ≠ T.atLabel i) :
    ∀ᶠ s in 𝓝 t, CleanBase T p (a s) (b s) := by
  have l := h.left t ht
  have r := h.right t ht
  have edge := base_interior h.hp h.u h.v h.area ht l r g free
  have view := view_endpoints h.hp edge l r
  have bare : Bare T p (a t) (b t) := by
    apply bare_of_free h.hp g
    intro s hs
    rcases hs.1.eq_or_lt with e|e
    · rw [←e,g.start]
      exact l
    rcases hs.2.eq_or_lt with f|f
    · rw [f,g.finish]
      exact r
    exact free _ ⟨e,f⟩
  have c := (h.u.cont.prodMk h.v.cont).continuousAt (Icc_mem_nhds ht.1 ht.2)
  exact c.eventually (view.and (bare.near h.hp))

theorem RadialData.range (h : RadialData T p z x y a b) :
    ∃ r ∈ Set.Ioc (0:ℝ) 1, (∀ t ∈ Set.Ioo (0:ℝ) r, CleanBase T p (a t) (b t)) ∧
      (r < 1 → ∀ γ, Strand T p (a r) (b r) γ →
        ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ i, γ s = T.atLabel i) := by
  obtain ⟨r,hr,prior,stop⟩ := first_scale (P:=fun t => CleanBase T p (a t) (b t))
    (h.start.and h.bare)
  refine ⟨r,hr,prior,?_⟩
  intro lt γ g
  by_contra! bad
  exact stop lt (h.extend ⟨hr.1,lt⟩ g bad)

end Oct.Marked
