import MotionSide
import Mathlib.Topology.Order.Compact

/-! Local convexity in the intrinsic metric is derived from positivity on
pairs of incident faces. Labels need not have pairwise distinct images. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Filter
open scoped Topology
namespace Oct.Motion

theorem radius_of_near {X : Type} [TopologicalSpace X] [CompactSpace X]
    {m : X} {d : X → ℝ} (hc : Continuous d)
    (hn : ∀ x, 0 ≤ d x) (hz : ∀ x, d x = 0 → m = x)
    {P : X × X → Prop} (h : ∀ᶠ q in 𝓝 (m,m), P q) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, d x < r → d y < r → P (x,y) := by
  obtain ⟨U,hsub,hU,hm⟩ := mem_nhds_iff.mp h
  by_cases ne : Uᶜ.Nonempty
  · let E : X × X → ℝ := fun q => d q.1 + d q.2
    have cont : Continuous E := (hc.comp continuous_fst).add (hc.comp continuous_snd)
    obtain ⟨q,hq,best⟩ := hU.isClosed_compl.isCompact.exists_isMinOn ne cont.continuousOn
    have pos : 0 < E q := by
      by_contra! k
      unfold E at k
      have a := hn q.1
      have b := hn q.2
      have e : (m,m) = q := Prod.ext (hz _ (by linarith)) (hz _ (by linarith))
      exact hq (e ▸ hm)
    refine ⟨E q / 2, by linarith, ?_⟩
    intro x y a b
    apply hsub
    by_contra bad
    have hle : E q ≤ d x + d y := best (show (x,y) ∈ Uᶜ from bad)
    linarith
  · refine ⟨1,zero_lt_one,fun x y _ _ => hsub ?_⟩
    by_contra bad
    exact ne ⟨(x,y),bad⟩

namespace Mesh

variable {V : Type} [DecidableEq V] (T : Mesh V)
  (n : ℕ) (p : V → XY) {f g : Face T.faces} {x y : T.Pt} {i j : V}

theorem through_side (hp : Positive T.faces (placement p)) (hfg : f ≠ g) (hij : i ≠ j)
    (ia : i ∈ f.val) (ja : j ∈ f.val) (ib : i ∈ g.val) (jb : j ∈ g.val)
    (ha : x ∈ panel T.faces f) (hb : y ∈ panel T.faces g)
    (q : Axis (p i) (p j))
    (hx : q.along (T.coords p x) ∈ Set.Icc (0:ℝ) 1)
    (hy : q.along (T.coords p y) ∈ Set.Icc (0:ℝ) 1) :
    G n (T.coords p x - T.coords p y) = T.rho n p x y := by
  have sign := T.opposite p hp hfg hij ia ja ib jb ha hb q hx hy
  obtain ⟨t,ht,hu,u,hu₁,hu₂,e⟩ := q.cuts sign hx hy
  obtain ⟨z,za,zb,hz⟩ := T.shared p hu₁ hu₂ ia ja ib jb
  refine le_antisymm (T.rho_lower n p x y) ((T.triangle n p x z y).trans ?_)
  rw [T.on_panel n p ha za, T.on_panel n p zb hb, hz, ← e]
  let a := T.coords p x
  let b := T.coords p y
  have he : a - mix t a b = t • (a-b) := by unfold mix; rw [sub_smul, one_smul, smul_sub]; abel
  have hf : mix t a b - b = (1-t) • (a-b) := by
    unfold mix
    rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  change G n (a - mix t a b) + G n (mix t a b - b) ≤ G n (a-b)
  rw [he, hf, G_smul, G_smul, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith

theorem chart_pair (hp : Positive T.faces (placement p)) (m : T.Pt)
    (hm : ∀ i, m ≠ T.atLabel i) (f g : Face T.faces) :
    ∀ᶠ z in 𝓝 (m,m), z.1 ∈ panel T.faces f → z.2 ∈ panel T.faces g →
      G n (T.coords p z.1 - T.coords p z.2) = T.rho n p z.1 z.2 := by
  by_cases hfg : f = g
  · subst g
    exact Eventually.of_forall (fun _ a b => (T.on_panel n p a b).symm)
  by_cases hf : m ∈ panel T.faces f
  case neg =>
    have near : ∀ᶠ x in 𝓝 m, x ∉ panel T.faces f := (closed_panel _).isOpen_compl.mem_nhds hf
    filter_upwards [(continuous_fst.tendsto (m,m)).eventually near] with z hz a
    exact False.elim (hz a)
  by_cases hg : m ∈ panel T.faces g
  case neg =>
    have near : ∀ᶠ x in 𝓝 m, x ∉ panel T.faces g := (closed_panel _).isOpen_compl.mem_nhds hg
    filter_upwards [(continuous_snd.tendsto (m,m)).eventually near] with z hz _ b
    exact False.elim (hz b)
  obtain ⟨i,j,hij,hi,hj⟩ := T.two_positive m hm
  have ia := T.pos_mem hf hi
  have ja := T.pos_mem hf hj
  have ib := T.pos_mem hg hi
  have jb := T.pos_mem hg hj
  have distinct : p i ≠ p j := by
    intro eq
    apply hij
    apply T.at_inj
    refine hp _ _ (Or.inl rfl) _ (show T.atLabel i ∈ panel T.faces f from dirac_mem ia)
      _ (show T.atLabel j ∈ panel T.faces f from dirac_mem ja) (Plane.ext ?_)
    exact (T.at_coords p i).trans (eq.trans (T.at_coords p j).symm)
  let q := Axis.construct distinct
  obtain ⟨sum,eq⟩ := T.side_coords p hfg hij ia ja ib jb hf hg
  have hin : q.along (T.coords p m) ∈ Set.Ioo (0:ℝ) 1 := by
    rw [eq, q.foot_along]
    exact ⟨hj,by linarith⟩
  have inside : ∀ᶠ x in 𝓝 m, q.along (T.coords p x) ∈ Set.Icc (0:ℝ) 1 :=
    (q.continuous_along.comp (T.coords_cont p)).continuousAt.eventually
      (Icc_mem_nhds hin.1 hin.2)
  filter_upwards [(continuous_fst.tendsto (m,m)).eventually inside,
    (continuous_snd.tendsto (m,m)).eventually inside] with z hx hy a b
  exact T.through_side n p hp hfg hij ia ja ib jb a b q hx hy

theorem chart (hp : Positive T.faces (placement p)) (m : T.Pt)
    (hm : ∀ i, m ≠ T.atLabel i) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, T.rho n p m x < r → T.rho n p m y < r →
      G n (T.coords p x - T.coords p y) = T.rho n p x y := by
  have near : ∀ᶠ z in 𝓝 (m,m), ∀ f g : Face T.faces,
      z.1 ∈ panel T.faces f → z.2 ∈ panel T.faces g →
        G n (T.coords p z.1 - T.coords p z.2) = T.rho n p z.1 z.2 :=
    eventually_all.mpr (fun f => eventually_all.mpr (T.chart_pair n p hp m hm f))
  apply radius_of_near (P := fun z => G n (T.coords p z.1 - T.coords p z.2) =
    T.rho n p z.1 z.2) (T.rho_cont n p m)
      (fun x => (T.reaches n p m x).nonneg) (fun x => (T.rho_zero n p hp m x).mp)
  filter_upwards [near] with z hz
  obtain ⟨i,hi⟩ := panel_cover z.1
  obtain ⟨j,hj⟩ := panel_cover z.2
  exact hz i j hi hj

def surface (hp : Positive T.faces (placement p)) : Surface T.Pt V n where
  d := T.rho n p
  p := T.coords p
  label := T.atLabel
  inj := T.at_inj
  nonneg x y := (T.reaches n p x y).nonneg
  sym x y := (T.reaches n p x y).comm
  zero := T.rho_zero n p hp
  tri := T.triangle n p
  lower := T.rho_lower n p
  continuous := T.rho_cont n p
  develops := T.coords_cont p
  split := T.divide n p
  seed x y h := by
    obtain ⟨_,_,q⟩ := T.rho_attains n p x y
    exact T.seed_route n p hp q rfl h
  chart := T.chart n p hp

end Mesh
end Oct.Motion
