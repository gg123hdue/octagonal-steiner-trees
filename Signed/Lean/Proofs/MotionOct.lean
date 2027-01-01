import MotionLiftPoint

/-! A local octagonal chord estimate stable under simultaneous
perturbations of the mesh and the two endpoints. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion

def foot (a b x : XY) : ℝ := dot (b-a) (x-a) / sqLen (b-a)

theorem foot_near {X : Type} [TopologicalSpace X] {a b x : X → XY}
    (u : Continuous a) (v : Continuous b) (w : Continuous x) {o : X}
    (h : a o ≠ b o) (inside : (Axis.construct h).along (x o) ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ y in 𝓝 o, foot (a y) (b y) (x y) ∈ Set.Icc (0:ℝ) 1 := by
  have nz : sqLen (b o - a o) ≠ 0 :=
    fun e => h (sub_eq_zero.mp (Axis.square_zero e)).symm
  have d : Continuous (fun y => dot (b y - a y) (x y - a y)) := by unfold dot; fun_prop
  have e : Continuous (fun y => sqLen (b y - a y)) := by unfold sqLen; fun_prop
  have c : ContinuousAt (fun y => foot (a y) (b y) (x y)) o :=
    d.continuousAt.div e.continuousAt nz
  exact c.eventually (Icc_mem_nhds inside.1 inside.2)

namespace Mesh
variable {V : Type} [DecidableEq V] (T : Mesh V) (p : V → XY)
  {x y : T.Pt} {i j : V} {f g : Face T.faces}

abbrev oct (q : V → XY) := pathDist T.faces (placement q)

theorem oct_triangle (x y z : T.Pt) :
    T.oct p x z ≤ T.oct p x y + T.oct p y z :=
  (T.polygon.joined _ x y).triangle (T.polygon.joined _ y z)

theorem oct_symm (x y : T.Pt) : T.oct p x y = T.oct p y x :=
  (T.polygon.joined _ x y).comm

theorem oct_panel (hx : x ∈ panel T.faces f) (hy : y ∈ panel T.faces f) :
    T.oct p x y = N (T.coords p x - T.coords p y) := intrinsic_same_face f hx hy

theorem oct_side (hp : Positive T.faces (placement p)) (hfg : f ≠ g) (hij : i ≠ j)
    (ia : i ∈ f.val) (ja : j ∈ f.val) (ib : i ∈ g.val) (jb : j ∈ g.val)
    (ha : x ∈ panel T.faces f) (hb : y ∈ panel T.faces g)
    (q : Axis (p i) (p j))
    (hx : q.along (T.coords p x) ∈ Set.Icc (0:ℝ) 1)
    (hy : q.along (T.coords p y) ∈ Set.Icc (0:ℝ) 1) :
    N (T.coords p x - T.coords p y) = T.oct p x y := by
  have sign := T.opposite p hp hfg hij ia ja ib jb ha hb q hx hy
  obtain ⟨t,ht,hu,u,hu₁,hu₂,e⟩ := q.cuts sign hx hy
  obtain ⟨z,za,zb,hz⟩ := T.shared p hu₁ hu₂ ia ja ib jb
  refine le_antisymm ((T.polygon.joined (placement p) x y).chord) ((T.oct_triangle p x z y).trans ?_)
  rw [T.oct_panel p ha za, T.oct_panel p zb hb, hz, ← e]
  let a := T.coords p x
  let b := T.coords p y
  have he : a - mix t a b = t • (a-b) := by unfold mix; rw [sub_smul, one_smul, smul_sub]; abel
  have hf : mix t a b - b = (1-t) • (a-b) := by
    unfold mix
    rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  change N (a - mix t a b) + N (mix t a b - b) ≤ N (a-b)
  rw [he, hf, N_smul, N_smul, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith

theorem star_cover (h : T.Star x y) (hy : y ∈ panel T.faces f) :
    x ∈ panel T.faces f := by
  obtain ⟨g,hx⟩ := panel_cover x
  have zero (i : V) (hi : i ∉ f.val) : x.val i = 0 := by
    by_contra bad
    exact hi (T.pos_mem hy (h i (lt_of_le_of_ne (hx.1 i) (Ne.symm bad))))
  refine ⟨hx.1,zero,?_⟩
  rw [Finset.sum_subset (show f.val ⊆ vertices T.faces from fun i _ => T.full i)
      (fun i _ hi => zero i hi),
    ← Finset.sum_subset (show g.val ⊆ vertices T.faces from fun i _ => T.full i)
      (fun i _ hi => hx.2.1 i hi),hx.2.2]

abbrev Triple (V : Type) := (V → XY) × XY × XY

theorem near_pair (hp : Positive T.faces (placement p)) (x : T.Pt)
    (f g : Face T.faces) :
    ∀ᶠ w : Triple V in 𝓝 (p,T.coords p x,T.coords p x), ∀ u v : T.Pt,
      u ∈ panel T.faces f → v ∈ panel T.faces g →
      T.Lift w.1 x w.2.1 u → T.Star x v → T.coords w.1 v = w.2.2 →
      T.oct w.1 u v = N (w.2.1 - w.2.2) := by
  by_cases hfg : f = g
  · subst g
    refine Eventually.of_forall fun w u v hu hv h _ e => ?_
    rw [T.oct_panel w.1 hu hv,h.2.2,e]
  by_cases hf : x ∈ panel T.faces f
  case neg => exact Eventually.of_forall fun _ _ _ a _ h => (hf (T.star_cover h.1 a)).elim
  by_cases hg : x ∈ panel T.faces g
  case neg => exact Eventually.of_forall fun _ _ _ _ b _ h => (hg (T.star_cover h b)).elim
  by_cases label : ∃ i, x = T.atLabel i
  · obtain ⟨i,rfl⟩ := label
    refine Eventually.of_forall fun w u v _ hv h _ e => ?_
    rw [T.oct_panel w.1 (show u ∈ panel T.faces g by rwa [h.2.1 i rfl]) hv,h.2.2,e]
  obtain ⟨i,j,ne,hi,hj⟩ := T.two_positive x (not_exists.mp label)
  have ia := T.pos_mem hf hi
  have ja := T.pos_mem hf hj
  have ib := T.pos_mem hg hi
  have jb := T.pos_mem hg hj
  have h := T.edge_ne p hp ne ia ja
  have inside : (Axis.construct h).along (T.coords p x) ∈ Set.Ioo (0:ℝ) 1 := by
    obtain ⟨sum,eq⟩ := T.side_coords p hfg ne ia ja ib jb hf hg
    rw [eq,Axis.foot_along]
    exact ⟨hj,by linarith⟩
  have c (i : V) : Continuous (fun w : Triple V => w.1 i) :=
    (continuous_apply i).comp continuous_fst
  let o : Triple V := (p,T.coords p x,T.coords p x)
  filter_upwards [(continuous_fst.tendsto o).eventually (T.positive_near p hp),
    foot_near (c i) (c j) continuous_snd.fst (o:=o) h inside,
    foot_near (c i) (c j) continuous_snd.snd (o:=o) h inside] with w pos a b u v hu hv k _ e
  rw [← k.2.2,← e]
  apply (T.oct_side w.1 pos hfg ne ia ja ib jb hu hv
    (Axis.construct (T.edge_ne w.1 pos ne ia ja)) ?_ ?_).symm
  · rw [k.2.2]; exact a
  · rw [e]; exact b

theorem near_star (hp : Positive T.faces (placement p)) (x : T.Pt) :
    ∀ᶠ w : Triple V in 𝓝 (p,T.coords p x,T.coords p x), ∀ u v : T.Pt,
      T.Lift w.1 x w.2.1 u → T.Star x v → T.coords w.1 v = w.2.2 →
      T.oct w.1 u v = N (w.2.1 - w.2.2) := by
  have near := eventually_all.mpr fun f => eventually_all.mpr (T.near_pair p hp x f)
  filter_upwards [near] with w h u v
  obtain ⟨f,hf⟩ := panel_cover u
  obtain ⟨g,hg⟩ := panel_cover v
  exact h f g u v hf hg

end Mesh
end Oct.Motion
