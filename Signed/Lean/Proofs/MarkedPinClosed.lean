import MarkedPin

/-! Incidence tests are closed. Absence of a label on one base therefore
persists on a neighborhood. A single incidence also varies continuously
at every parameter where its value is forced. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Filter
open scoped Topology

theorem compact_reject {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {B : X → Y → Prop} (closed : IsClosed {z : X × Y | B z.1 z.2})
    {S : Set Y} (compact : IsCompact S) {x : X} (bad : ∀ y ∈ S, ¬ B x y) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ S, ¬B z y := by
  have sub : ({x} : Set X) ×ˢ S ⊆ {z : X × Y | B z.1 z.2}ᶜ := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    have e : a=x := ha
    subst a
    exact bad _ hb
  obtain ⟨U,W,op,_,f,g,h⟩ := generalized_tube_lemma isCompact_singleton compact
    closed.isOpen_compl sub
  filter_upwards [op.mem_nhds (f (Set.mem_singleton _))] with z hz y hy
  exact h (show (z,y) ∈ U ×ˢ W from ⟨hz,g hy⟩)

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {x y z : T.Pt} {u : ℝ → T.Pt} {r : ℝ}

theorem pin_closed (hp : Positive T.faces (Mesh.placement p)) {Z : Type*} [TopologicalSpace Z]
    {a b m : Z → T.Pt} {t : Z → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ht : Continuous t) (hm : Continuous m) :
    IsClosed {v | Pin T p (a v) (b v) (t v) (m v)} := by
  have c : Continuous (fun v => mix (t v) (T.coords p (a v)) (T.coords p (b v))) :=
    ((continuous_const.sub ht).smul ((T.coords_cont p).comp ha)).add
      (ht.smul ((T.coords_cont p).comp hb))
  exact ((sight_closed hp).preimage (ha.prodMk hm)).inter
    (isClosed_eq ((T.coords_cont p).comp hm) c)

theorem no_pin_near (hp : Positive T.faces (Mesh.placement p))
    (h : ∀ r ∈ Set.Icc (0:ℝ) 1, ¬ Pin T p x y r z) :
    ∀ᶠ q in 𝓝 (x,y), ∀ r ∈ Set.Icc (0:ℝ) 1, ¬ Pin T p q.1 q.2 r z :=
  compact_reject (B:=fun q : T.Pt × T.Pt => fun r => Pin T p q.1 q.2 r z)
    (pin_closed hp continuous_fst.fst continuous_fst.snd continuous_snd continuous_const)
    isCompact_Icc h

theorem Bare.near (h : Bare T p x y) (hp : Positive T.faces (Mesh.placement p)) :
    ∀ᶠ q in 𝓝 (x,y), Bare T p q.1 q.2 :=
  eventually_all.mpr fun i => no_pin_near hp (h i)

theorem Pin.cont (hp : Positive T.faces (Mesh.placement p))
    (h : ∀ v, Pin T p x y r v → z=v)
    {ι : Type*} {l : Filter ι} {a b m : ι → T.Pt} {s : ι → ℝ}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y))
    (hs : Tendsto s l (𝓝 r)) (k : ∀ᶠ i in l, Pin T p (a i) (b i) (s i) (m i)) :
    Tendsto m l (𝓝 z) := by
  apply tendsto_def.mpr
  intro U hu
  obtain ⟨A,sub,op,hit⟩ := mem_nhds_iff.mp hu
  let B := fun q : (T.Pt × T.Pt) × ℝ => fun v => Pin T p q.1.1 q.1.2 q.2 v
  have closed : IsClosed {z : ((T.Pt × T.Pt) × ℝ) × T.Pt | B z.1 z.2} :=
    pin_closed hp continuous_fst.fst.fst continuous_fst.fst.snd continuous_fst.snd continuous_snd
  have bad (v) (hv : v ∈ Aᶜ) : ¬ B ((x,y),r) v := by
    intro e
    exact hv ((h v e) ▸ hit)
  have n := compact_reject closed op.isClosed_compl.isCompact bad
  filter_upwards [k,((ha.prodMk_nhds hb).prodMk_nhds hs).eventually n] with i e w
  exact sub (Classical.byContradiction fun no => w (m i) no e)

end Oct.Marked
