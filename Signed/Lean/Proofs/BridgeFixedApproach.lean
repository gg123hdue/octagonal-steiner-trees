import BridgeFixedLive
import MotionSmoothTree
/-! Closed-star lifting retains a specified weak drawing in all coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice Oct.Marked Oct.Smooth
open Oct.Motion (XY Labels)
open Oct.Motion.Layout
open Oct.Arbor (chosen)
open Oct.Extremal (dev cost)
open scoped Classical
open Filter _root_.Topology

variable {M J V : Type} [DecidableEq V]
variable {A : Motion.Tree M J} {T : Motion.Mesh V} {a : Option M ↪ V}
variable {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {lift : Node M J → T.Pt}

variable [Fintype M] [Fintype J]

section Layout

variable {K : Type} [DecidableEq M] [DecidableEq K]
  {U : Motion.Mesh (Motion.Labels M K)} {q : Motion.Labels M K → XY}
  {y : Node M J → U.Pt}

theorem Frozen.layout_sites (h : Frozen A U (chosen M K) q s l y)
    (regular : Live A U q l y) :
    ∃ z : Motion.Layout M J K, z.T = A ∧ z.p = q ∧ z.l = l ∧ z.s = s ∧ ∃ reg : z.Regular U, reg.site = y := by
  let z : Motion.Layout M J K := ⟨A,l,s,q ∘ Sum.inr,regular.full,h.lo,h.hi⟩
  have at0 : y none = U.atLabel (.inl none) := h.root
  have atM (i : M) : y (some (.inl i)) = U.atLabel (.inl (some i)) := h.mark i
  have eq : z.p=q := by
    funext i
    rcases i with (_|i)|i
    · exact h.toFixed.origin.symm
    · have e := h.coords (some (.inl i))
      rw [atM,U.at_coords] at e
      exact e.symm
    · rfl
  refine ⟨z,rfl,eq,rfl,rfl,⟨y,at0,atM,regular.inner,?_,?_⟩,rfl⟩
  · intro j
    rw [eq]
    exact h.coords (joint j)
  · rw [eq]
    exact regular.edges

end Layout

private def compatible (T : Motion.Mesh V) (x y : T.Pt) : Prop :=
  ∃ f : Face T.faces, x ∈ panel T.faces f ∧ y ∈ panel T.faces f

private theorem compatible_closed (T : Motion.Mesh V) (x : T.Pt) :
    IsClosed {y | compatible T x y} := by
  unfold compatible
  rw [Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro f
  by_cases h : x ∈ panel T.faces f
  · simp only [h,true_and]
    exact closed_panel f
  simp [h]

variable {K : Type} [Fintype K] [DecidableEq M] [DecidableEq K]
  {z : Motion.Layout M J K} {U : Motion.Mesh (Labels M K)} (h : z.Regular U)
  {S : Set (FixedState M J U)}

omit [Fintype K] in
private theorem lifts_close (hp : Positive U.faces (Motion.Mesh.placement z.p))
    (close : S ∈ 𝓝 (z.p,(z.l,z.s),h.site)) :
    ∀ᶠ w in 𝓝 z.centre, ∀ Y : Node M J → U.Pt,
      (∀ i, U.Lift w.1 (h.site i) (z.target w i) (Y i)) → (w.1,w.2,Y) ∈ S := by
  obtain ⟨O,sub,op,at0⟩ := mem_nhds_iff.mp close
  let X := Motion.Layout.State M J K
  let Y := Node M J → U.Pt
  let E : Set (X × Y) := {v | ∀ i, compatible U (h.site i) (v.2 i) ∧
      U.coords v.1.1 (v.2 i) = z.target v.1 i}
  let out : Set (X × Y) := {v | (v.1.1,v.1.2,v.2) ∉ O}
  have ce : IsClosed E := by
    unfold E
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    have site : Continuous (fun x : X × Y => x.2 i) := (continuous_apply _).comp continuous_snd
    exact ((compatible_closed U (h.site i)).preimage site).inter (isClosed_eq
      (U.coords_joint.comp ((continuous_fst.comp continuous_fst).prodMk site))
      ((z.T.node_cont i).comp (continuous_snd.comp continuous_fst)))
  have co : IsClosed out := op.isClosed_compl.preimage
    (show Continuous (fun v : X × Y => (v.1.1,v.1.2,v.2)) from
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have absent : z.centre ∉ Prod.fst '' (E ∩ out) := by
    rintro ⟨⟨w,y⟩,⟨sites,outside⟩,eq⟩
    change w = z.centre at eq
    subst w
    have e : y = h.site := by
      funext i
      obtain ⟨⟨f,hx,hy⟩,trace⟩ := sites i
      change U.coords z.p (y i) = z.target z.centre i at trace
      apply (U.polygon.dist_zero hp _ _).mp
      change U.oct z.p (y i) (h.site i) = 0
      rw [U.oct_panel z.p hy hx,h.centre_eq,trace,sub_self,N_zero]
    subst y
    exact outside at0
  have bad := isClosedMap_fst_of_compactSpace (E ∩ out) (ce.inter co)
  have clear : ∀ᶠ w in 𝓝 z.centre, w ∉ Prod.fst '' (E ∩ out) :=
    bad.isOpen_compl.mem_nhds absent
  filter_upwards [clear] with w good y hy
  apply sub
  by_contra outside
  apply good
  refine ⟨(w,y),⟨fun i => ?_,outside⟩,rfl⟩
  obtain ⟨f,hf⟩ := panel_cover (y i)
  exact ⟨⟨f,U.star_cover (hy i).1 hf,hf⟩,(hy i).2.2⟩

private theorem lift_fixed_close (hp : Positive U.faces (Motion.Mesh.placement z.p))
    (close : S ∈ 𝓝 (z.p,(z.l,z.s),h.site)) :
    ∀ᶠ w in 𝓝 z.centre, z.matchesMarks w →
      ∃ Y, Oct.Bridge.Rooted.Fixed z.T U (markMap M K) w.1 w.2.2 w.2.1 Y ∧ (w.1,w.2,Y) ∈ S := by
  filter_upwards [h.lift_sites hp,h.lift_smooth_edges 0 hp,lifts_close h hp close] with w sites edges near k
  obtain ⟨Y,hy⟩ := sites k
  refine ⟨Y,⟨(hy none).2.1 _ h.root,fun m => (hy _).2.1 _ (h.mark m),
    fun i => (hy i).2.2,fun e => le_antisymm (edges e _ _ (hy _) (hy _)) ?_⟩,near Y hy⟩
  have low := U.rho_lower 0 w.1 (Y (z.T.parent e)) (Y (some e))
  rw [(hy _).2.2,(hy _).2.2,Oct.Rounded.G_sub_comm] at low
  unfold target at low
  rw [z.T.difference] at low
  exact low

theorem neighbourhood_compatible (hp : Positive U.faces (Motion.Mesh.placement z.p))
    (one : ∑ e, z.l e = 1) (slack : ∀ i, sqLen (z.p i) < 4)
    (close : S ∈ 𝓝 (z.p,(z.l,z.s),h.site)) :
    ∃ Z ∈ 𝓝 (z.l,z.s), ∀ᶠ a in 𝓝 z.p, z.Feasible Z a →
      ∃ s l Y, Frozen z.T U (markMap M K) a s l Y ∧ (a,(l,s),Y) ∈ S := by
  obtain ⟨V,hv,Z,hu,lift⟩ := mem_nhds_prod_iff.mp (lift_fixed_close h hp close)
  have cap : ∀ᶠ a in 𝓝 z.p, ∀ i, sqLen (a i) < 4 := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun a : Labels M K → XY => sqLen (a i)) := by
      unfold sqLen
      fun_prop
    exact c.continuousAt.eventually_lt continuousAt_const (slack i)
  refine ⟨Z,hu,?_⟩
  filter_upwards [U.positive_near z.p hp,eventually_mem_set.mpr hv,cap] with a pos ha small feasible
  obtain ⟨m,hm,e,l,u,c,base,leaves,_⟩ := feasible
  obtain ⟨Y,hY,hclose⟩ := lift (show (a,m) ∈ V ×ˢ Z from ⟨ha,hm⟩) ⟨base,leaves⟩
  exact ⟨m.2,m.1,Y,⟨hY,l,u,fun i => (e i).le,c.trans one,
    pos.valid U.polygon,fun i => (small i).le⟩,hclose⟩

end Oct.Bridge.Rooted
