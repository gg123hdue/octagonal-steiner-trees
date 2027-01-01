import MotionSpokeAvoid
import MarkedChord

/-! The first transverse comparison geodesic containing a label
other than the apex is itself straight. This includes the case of
radii on the boundary and the case of collinear developments. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V}
    {p : V → XY} {z x y : V} {a b : ℝ → T.Pt}

theorem first_crossing (hp : Positive T.faces (Mesh.placement p))
    (u : Chord (T.surface 0 p hp) (T.atLabel z) (T.atLabel x) a)
    (v : Chord (T.surface 0 p hp) (T.atLabel z) (T.atLabel y) b)
    (away : ∀ t ∈ Set.Ioo (0:ℝ) 1, ¬ T.between 0 p (a t) (b t) (T.atLabel z)) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, Sight T p (a t) (b t) ∧
      ∃ i, T.between 0 p (a t) (b t) (T.atLabel i) := by
  let S := T.surface 0 p hp
  let E : Set ℝ := Set.Icc 0 1
  let cut := fun i : V => {q : T.Pt × T.Pt | S.On q.1 q.2 (T.atLabel i)}
  let C := ⋃ i ∈ (Finset.univ.erase z), cut i
  let pair := fun t : ℝ => (a t,b t)
  have cd : Continuous (fun q : T.Pt × T.Pt => S.d q.1 q.2) :=
    continuous_intrinsic closed_panel panel_cover (T.smooth_cont 0 p) (T.reaches 0 p)
  have cont : ContinuousOn pair E := u.cont.prodMk v.cont
  have closed : IsClosed C := by
    apply isClosed_biUnion_finset
    intro i _
    exact isClosed_eq ((cd.comp (continuous_fst.prodMk continuous_const)).add
      (cd.comp (continuous_const.prodMk continuous_snd))) cd
  have comp : IsCompact (E ∩ pair ⁻¹' C) :=
    isCompact_Icc.of_isClosed_subset (cont.preimage_isClosed_of_isClosed isClosed_Icc closed)
      Set.inter_subset_left
  have ne : x ≠ z := by
    intro eq
    have zero : S.d (T.atLabel z) (T.atLabel x) = 0 := (S.zero _ _).mpr (congrArg T.atLabel eq.symm)
    exact u.pos.ne' zero
  have final : (1:ℝ) ∈ E ∩ pair ⁻¹' C := by
    refine ⟨⟨zero_le_one,le_rfl⟩,Set.mem_iUnion₂.mpr ⟨x,Finset.mem_erase.mpr
      ⟨ne,Finset.mem_univ _⟩,?_⟩⟩
    change S.On (a 1) (b 1) (T.atLabel x)
    rw [u.finish]
    unfold Surface.On
    rw [S.diag,zero_add]
  obtain ⟨t,⟨ht,where'⟩,first⟩ := comp.exists_isMinOn ⟨1,final⟩ continuous_id.continuousOn
  obtain ⟨i,hi,pin⟩ := Set.mem_iUnion₂.mp where'
  change S.On (a t) (b t) (T.atLabel i) at pin
  have pos : 0 < t := by
    apply lt_of_le_of_ne ht.1
    intro e
    rw [←e,u.start,v.start] at pin
    unfold Surface.On at pin
    rw [S.diag] at pin
    have neq := T.at_inj.ne (Finset.mem_erase.mp hi).1
    exact (add_pos (S.pos neq.symm) (S.pos neq)).ne' pin
  refine ⟨t,⟨pos,ht.2⟩,?_,i,pin⟩
  let direct := {q : T.Pt × T.Pt | Sight T p q.1 q.2}
  have dc : IsClosed direct := isClosed_eq cd ((G_cont 0).comp
    (((T.coords_cont p).comp continuous_fst).sub ((T.coords_cont p).comp continuous_snd)))
  have pre : Set.Ioo (0:ℝ) t ⊆ E ∩ pair ⁻¹' direct := by
    intro r hr
    have er : r ∈ E := ⟨hr.1.le,hr.2.le.trans ht.2⟩
    refine ⟨er,?_⟩
    change Sight T p (a r) (b r)
    by_cases eq : a r = b r
    · rw [Sight,eq,sub_self,G_zero]
      exact S.diag _
    apply Eq.symm
    apply S.straight_of_clear eq
    intro j hj
    by_cases jz : j = z
    · subst j
      exact (away r ⟨hr.1,hr.2.trans_le ht.2⟩ hj).elim
    have incl : r ∈ E ∩ pair ⁻¹' C :=
      ⟨er,Set.mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨jz,Finset.mem_univ _⟩,hj⟩⟩
    exact (hr.2.not_ge (first incl)).elim
  have closed' := cont.preimage_isClosed_of_isClosed isClosed_Icc dc
  have endpt : t ∈ closure (Set.Ioo 0 t) := by
    rw [closure_Ioo pos.ne]
    exact ⟨pos.le,le_rfl⟩
  exact (closure_minimal pre closed' endpt).2

end Oct.Motion.Spoke
