import MotionRigidity
import Mathlib.Topology.Order.Compact

/-! Exact two-stage maximization on a finite family of compact sets.
Passing to an image in the objective plane avoids selecting maximizers
on fibers that may be empty. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Motion.Tilt

variable {V : Type} [Fintype V] {I : Type*}

theorem radii_cont : Continuous (radii : (V → XY) → ℝ) := by
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp
    (flatten : (V → XY) →ₗ[ℝ] _).continuous_of_finiteDimensional).pow 2

theorem choose_max {S : Set I} (fin : S.Finite) {X : I → Set (V → XY)}
    (cmp : ∀ T ∈ S, IsCompact (X T)) (ne : ∃ T ∈ S, (X T).Nonempty)
    (F : I → (V → XY) → ℝ) (cts : ∀ T ∈ S, ContinuousOn (F T) (X T)) :
    ∃ T ∈ S, ∃ p ∈ X T, ∀ U ∈ S, ∀ q ∈ X U,
      F U q ≤ F T p ∧ (F U q = F T p → radii q ≤ radii p) := by
  let image : I → Set (ℝ × ℝ) := fun T => (fun p => (F T p,radii p)) '' X T
  let B := ⋃ T ∈ S, image T
  have compact : IsCompact B := fin.isCompact_biUnion fun T hT =>
    (cmp T hT).image_of_continuousOn ((cts T hT).prodMk radii_cont.continuousOn)
  have mem {T : I} {p : V → XY} (a : T ∈ S) (b : p ∈ X T) : (F T p,radii p) ∈ B :=
    Set.mem_iUnion₂.mpr ⟨T,a,p,b,rfl⟩
  obtain ⟨T,hT,p,hp⟩ := ne
  obtain ⟨x,hx,first⟩ := compact.exists_isMaxOn ⟨_,mem hT hp⟩ continuous_fst.continuousOn
  let C := B ∩ {y | y.1 = x.1}
  have cc : IsCompact C := compact.inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨y,⟨hy,e⟩,second⟩ := cc.exists_isMaxOn ⟨x,hx,rfl⟩ continuous_snd.continuousOn
  obtain ⟨U,hU,q,hq,rfl⟩ := Set.mem_iUnion₂.mp hy
  change F U q = x.1 at e
  refine ⟨U,hU,q,hq,fun W hW r hr => ⟨(first (mem hW hr)).trans_eq e.symm,?_⟩⟩
  intro eq
  exact second (show (F W r,radii r) ∈ C from ⟨mem hW hr,eq.trans e⟩)

end Oct.Motion.Tilt
