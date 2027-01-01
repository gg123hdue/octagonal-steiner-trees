import MarkedReach

/-!
A compatible choice of all transverse segments below the critical
scale. Individual incidences are unique even at the apex.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y z : T.Pt} {a b : ℝ → T.Pt} {t r s : ℝ}
  {f : ℝ → ℝ → T.Pt}

structure Rows (T : Mesh V) (p : V → XY) (z x y : T.Pt) (a b : ℝ → T.Pt)
    (r : ℝ) (f : ℝ → ℝ → T.Pt) : Prop where
  data : RadialData T p z x y a b
  scale : r ∈ Set.Ioc (0:ℝ) 1
  apex : ∀ s, f 0 s = z
  row : ∀ t ∈ Set.Ico (0:ℝ) r, Strand T p (a t) (b t) (f t)
  bare : ∀ t ∈ Set.Ioo (0:ℝ) r, Bare T p (a t) (b t)

omit [Finite V] in
theorem RadialData.rows (h : RadialData T p z x y a b) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (prior : ∀ t ∈ Set.Ioo (0:ℝ) r, CleanBase T p (a t) (b t)) :
    ∃ f, Rows T p z x y a b r f := by
  classical
  have pick (t : ℝ) : ∃ u : ℝ → T.Pt,
      (t=0 → ∀ s, u s = z) ∧ (t ∈ Set.Ico (0:ℝ) r → Strand T p (a t) (b t) u) := by
    by_cases k : t ∈ Set.Ioo (0:ℝ) r
    · obtain ⟨u,g⟩ := (prior t k).1
      exact ⟨u,fun e => (k.1.ne' e).elim,fun _ => g⟩
    refine ⟨fun _ => z,fun _ _ => rfl,?_⟩
    intro w
    have e := w.1.eq_or_lt.resolve_right (fun a => k ⟨a,w.2⟩)
    rw [←e,h.u.start,h.v.start]
    exact ⟨rfl,rfl,continuousOn_const,fun _ _ => by unfold mix;module⟩
  choose f u using pick
  exact ⟨f,h,hr,(u 0).1 rfl,fun t => (u t).2,fun t k => (prior t k).2⟩

namespace Rows
theorem incident (h : Rows T p z x y a b r f) (ht : t ∈ Set.Ico (0:ℝ) r)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (w : T.Pt) (e : Pin T p (a t) (b t) s w) :
    f t s = w := by
  rcases ht.1.eq_or_lt with q|q
  · rw [←q,h.data.u.start,h.data.v.start] at e
    rw [←q,h.apex]
    exact Classical.byContradiction (fun k => no_pin_same h.data.hp k e)
  exact pin_unique h.data.hp (h.row _ ht) ((h.bare t ⟨q,ht.2⟩).free (h.row _ ht)) hs e

theorem along (h : Rows T p z x y a b r f) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ContinuousOn (fun t => f t s) (Set.Ico (0:ℝ) r) := by
  have sub : Set.Ico (0:ℝ) r ⊆ Set.Icc (0:ℝ) 1 :=
    fun _ ht => ⟨ht.1,ht.2.le.trans h.scale.2⟩
  intro t ht
  exact Pin.cont h.data.hp (h.incident ht hs)
    ((h.data.u.cont.mono sub) _ ht) ((h.data.v.cont.mono sub) _ ht) tendsto_const_nhds
    (by filter_upwards [self_mem_nhdsWithin] with v hv; exact pin_of_strand (h.row v hv) hs)

omit [Finite V] in
theorem expands (h : Rows T p z x y a b r f) (ht : t ∈ Set.Ico (0:ℝ) r)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    T.coords p (f t s) =
      mix t (T.coords p z) (mix s (T.coords p x) (T.coords p y)) := by
  have q : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le.trans h.scale.2⟩
  rw [(h.row _ ht).line _ hs,h.data.u.line _ q,h.data.v.line _ q]
  unfold mix
  module

theorem ray (h : Rows T p z x y a b r f) (ht : t ∈ Set.Ico (0:ℝ) r)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Strand T p z (f t s) (fun v => f (t*v) s) := by
  have sub : Set.MapsTo (fun v => t*v) (Set.Icc (0:ℝ) 1) (Set.Ico (0:ℝ) r) :=
    fun _ k => ⟨mul_nonneg ht.1 k.1,(mul_le_of_le_one_right ht.1 k.2).trans_lt ht.2⟩
  refine ⟨by rw [mul_zero,h.apex],by rw [mul_one],
    (h.along hs).comp (continuous_const.mul continuous_id).continuousOn sub,?_⟩
  intro v hv
  rw [h.expands (sub hv) hs,h.expands ht hs]
  unfold mix
  module

end Rows
end Oct.Marked
