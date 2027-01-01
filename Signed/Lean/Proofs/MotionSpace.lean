import MotionLift
import MotionTheorem

/-! Free labels have two independent coordinates. A fixed root removes
translation. We construct the two actual velocity spaces and prove their
dimensions, injectivity, and same-cost realizability. -/

set_option autoImplicit false
noncomputable section
open Filter Module Oct.Lattice
open scoped Topology
namespace Oct.Motion

abbrev Labels (M K : Type) := Option M ⊕ K

variable {M J K : Type}

def assemble (a : M → XY) (b : K → XY) : Labels M K → XY
  | .inl none => 0
  | .inl (some m) => a m
  | .inr k => b k

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

def appendFree (K : Type) (A : Y →ₗ[ℝ] (M → XY)) :
    (Y × (K → XY)) →ₗ[ℝ] (Labels M K → XY) where
  toFun w := assemble (A w.1) w.2
  map_add' x y := by
    funext i
    rcases i with (_|m)|k <;> simp [assemble]
  map_smul' c x := by
    funext i
    rcases i with (_|m)|k <;> simp [assemble]

theorem append_inj (A : Y →ₗ[ℝ] (M → XY)) (ha : Function.Injective A) :
    Function.Injective (appendFree K A) := by
  intro v w h
  refine Prod.ext (ha ?_) ?_
  · exact funext (fun m => congrFun h (.inl (some m)))
  · exact funext (fun k => congrFun h (.inr k))

variable [Fintype M] [Fintype J] [Fintype K]

def marked (M K : Type) [Fintype M] [DecidableEq M] [DecidableEq K] : Finset (Labels M K) :=
  Finset.univ.image Sum.inl

theorem label_count (M K : Type) [Fintype M] [Fintype K] :
    Fintype.card (Labels M K) = Fintype.card M + 1 + Fintype.card K := by
  rw [Fintype.card_sum, Fintype.card_option]

theorem ker_bound [FiniteDimensional ℝ Y] (F : Y →ₗ[ℝ] ℝ) :
    finrank ℝ Y ≤ finrank ℝ (LinearMap.ker F) + 1 := by
  have h := F.finrank_range_add_finrank_ker
  have b := (LinearMap.range F).finrank_le
  rw [finrank_self] at b
  omega

theorem plane_dim (I : Type) [Fintype I] : finrank ℝ (I → XY) = 2*Fintype.card I := by
  simp only [XY, finrank_pi_fintype, finrank_prod, finrank_self]
  simp [mul_comm]

structure Layout (M J K : Type) where
  T : Tree M J
  l : M ⊕ J → ℝ
  s : ℝ
  free : K → XY
  positive : ∀ e, 0 < l e
  lo : 0 ≤ s
  hi : s ≤ 1

namespace Layout

variable (z : Layout M J K)

def p : Labels M K → XY := assemble (z.T.leaf z.s z.l) z.free

def mixed : Prop := 0 < z.s ∧ z.s < 1

def Feasible (U : Set (Tree.Parameters M J)) (a : Labels M K → XY) : Prop :=
  ∃ w ∈ U, (∀ e, 0 < w.1 e) ∧ 0 ≤ w.2 ∧ w.2 ≤ 1 ∧
    (∑ e, w.1 e) = ∑ e, z.l e ∧ a (.inl none) = 0 ∧
    (∀ m, a (.inl (some m)) = z.T.leaf w.2 w.1 m) ∧
    (∑ e, N (z.T.diff w.2 w.1 e)) = ∑ e, N (z.T.diff z.s z.l e)

def Realizable (X : Y →ₗ[ℝ] (Labels M K → XY)) : Prop :=
  ∀ v, ∀ U ∈ 𝓝 (z.l,z.s), ∀ᶠ t in 𝓝 (0 : ℝ), z.Feasible U (z.p + t • X v)

omit [Fintype K] in
theorem feasible_of_same (a : M → XY) (b : K → XY) (t : ℝ)
    {U : Set (Tree.Parameters M J)} {w : Tree.Parameters M J} (hw : w ∈ U)
    (h : z.T.SameCost z.l z.s a t w) : z.Feasible U (z.p + t • assemble a b) := by
  obtain ⟨pos, low, high, rel, len, cost⟩ := h
  refine ⟨w, hw, pos, low, high, len, by simp [p, assemble], fun m => ?_, cost⟩
  exact (congrFun rel m).symm

abbrev Fixed (M J K : Type) [Fintype M] [Fintype J] :=
  LinearMap.ker (total (M ⊕ J)) × (K → XY)

def Xfix : Fixed M J K →ₗ[ℝ] (Labels M K → XY) :=
  appendFree K ((z.T.leaf z.s).comp (LinearMap.ker (total (M ⊕ J))).subtype)

omit [Fintype K] in
theorem fixed_inj : Function.Injective z.Xfix :=
  append_inj _ ((z.T.leaf_injective z.lo z.hi).comp Subtype.val_injective)

omit [Fintype K] in
theorem fixed_real : z.Realizable z.Xfix := by
  intro v U hu
  filter_upwards [z.T.fixed_motion z.l z.s z.positive z.lo z.hi v.1 hu] with t h
  obtain ⟨w,hw,hs,_⟩ := h
  exact z.feasible_of_same _ v.2 t hw hs

include z in
theorem dim_fixed :
    2*Fintype.card (Labels M K) ≤ finrank ℝ (Fixed M J K) + 4 := by
  have he := z.T.edge_count
  have hk := ker_bound (total (M ⊕ J))
  rw [finrank_pi] at hk
  rw [label_count, finrank_prod, plane_dim]
  omega

abbrev Mixed := LinearMap.ker (z.T.reading force) × (K → XY)

def Xmix : z.Mixed →ₗ[ℝ] (Labels M K → XY) :=
  appendFree K (LinearMap.ker (z.T.reading force)).subtype

omit [Fintype J] [Fintype K] in
theorem mixed_inj : Function.Injective z.Xmix := append_inj _ Subtype.val_injective

omit [Fintype K] in
theorem mixed_real [Nonempty J] (hm : z.mixed) : z.Realizable z.Xmix := by
  intro v U hu
  filter_upwards [z.T.mixed_motion z.l z.s z.positive hm.1 hm.2 v.1 hu] with t h
  obtain ⟨w,hw,hs,_⟩ := h
  exact z.feasible_of_same _ v.2 t hw hs

omit [Fintype J] in
theorem dim_mixed :
    2*Fintype.card (Labels M K) ≤ finrank ℝ z.Mixed + 3 := by
  have hk := ker_bound (z.T.reading force)
  rw [plane_dim] at hk
  rw [label_count, finrank_prod, plane_dim]
  omega

include z in
omit [Fintype K] in
theorem junction (hm : 2 ≤ Fintype.card M) : Nonempty J := by
  have he := z.T.edge_count
  rw [Fintype.card_sum] at he
  exact Fintype.card_pos_iff.mp (by omega)

end Layout
end Oct.Motion
