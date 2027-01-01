import MarkedOblique

/-!
An incidence on a candidate base is detected using the straight
segment from just its left endpoint. If one lift is label-free,
every such incidence is on that lift, by local injectivity.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y z : T.Pt} {u v : ℝ → T.Pt} {r : ℝ}

def Pin (T : Mesh V) (p : V → XY) (x y : T.Pt) (r : ℝ) (z : T.Pt) : Prop :=
  Sight T p x z ∧ T.coords p z = mix r (T.coords p x) (T.coords p y)

def Bare (T : Mesh V) (p : V → XY) (x y : T.Pt) : Prop :=
  ∀ i, ∀ r ∈ Set.Icc (0:ℝ) 1, ¬Pin T p x y r (T.atLabel i)

omit [Finite V] in
theorem pin_of_strand (g : Strand T p x y u) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Pin T p x y r (u r) := by
  have h := g.sub (a:=0) ⟨le_rfl,zero_le_one⟩ hr
  rw [g.start] at h
  exact ⟨⟨_,h⟩,g.line _ hr⟩

omit [Finite V] in
theorem Bare.free (h : Bare T p x y) (g : Strand T p x y u)
    (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (i : V) : u r ≠ T.atLabel i := by
  intro e
  exact h _ _ hr (e ▸ pin_of_strand g hr)

theorem strand_agree (hp : Positive T.faces (Mesh.placement p))
    (g : Strand T p x y u) (h : Strand T p x z v)
    (eq : T.coords p y = T.coords p z)
    (free : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i, u s ≠ T.atLabel i) : y = z := by
  let E : Set ℝ := Set.Icc 0 1
  have both : ContinuousOn (fun t => (u t,v t)) E := g.cont.prodMk h.cont
  let P := fun s t => u s = v s ↔ u t = v t
  suffices P 0 1 by simpa only [P,g.start,h.start,g.finish,h.finish,eq_self,true_iff] using this
  refine close_chain P ?_ (fun _ _ _ _ _ l r => l.trans r)
  intro s hs
  by_cases k : u s = v s
  · obtain ⟨W,w,inj⟩ := T.fiber_chart p hp Set.univ (free s hs)
    have z' : W ∈ 𝓝 (v s) := k ▸ w
    filter_upwards [eventually_nhdsWithin_iff.mp ((g.cont s hs).eventually w),
      eventually_nhdsWithin_iff.mp ((h.cont s hs).eventually z')] with t a b ht
    have e : u t = v t := inj ⟨Set.mem_univ _,a ht⟩ ⟨Set.mem_univ _,b ht⟩
      (by rw [g.line t ht,h.line t ht,eq])
    exact ⟨fun _ => iff_of_true e k,fun _ => iff_of_true k e⟩
  · have no : ∀ᶠ t in 𝓝[E] s, u t ≠ v t :=
      (both s hs).eventually (isClosed_diagonal.isOpen_compl.mem_nhds k)
    filter_upwards [eventually_nhdsWithin_iff.mp no] with t l ht
    exact ⟨fun _ => iff_of_false (l ht) k,fun _ => iff_of_false k (l ht)⟩

theorem pin_unique (hp : Positive T.faces (Mesh.placement p))
    (g : Strand T p x y u)
    (free : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i, u s ≠ T.atLabel i)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hz : Pin T p x y r z) : u r = z := by
  obtain ⟨⟨v,h⟩,eq⟩ := hz
  have l := g.sub (a:=0) ⟨le_rfl,zero_le_one⟩ hr
  rw [g.start] at l
  refine strand_agree hp l h ((g.line _ hr).trans eq.symm) ?_
  intro s hs
  apply free
  simpa only [mul_zero,zero_add] using
    (show s*r ∈ Set.Icc (0:ℝ) 1 from
      ⟨mul_nonneg hs.1 hr.1,(mul_le_of_le_one_left hr.1 hs.2).trans hr.2⟩)

theorem bare_of_free (hp : Positive T.faces (Mesh.placement p))
    (g : Strand T p x y u) (free : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i, u s ≠ T.atLabel i) :
    Bare T p x y := by
  intro i s hs h
  exact free _ hs i (pin_unique hp g free hs h)

end Oct.Marked
