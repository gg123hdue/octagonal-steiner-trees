import MotionMixed

/-! Exact same-cost deformations inside any prescribed neighbourhood
of the original parameters. Local realizability in a disk is intentionally
separated from these statements about the developed tree. -/

set_option autoImplicit false
noncomputable section
open Filter Module Oct.Lattice
open scoped Topology
namespace Oct.Motion

variable {M J : Type} [Fintype M] [Fintype J]

theorem linear_path {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p v : Y) :
    Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
  have h : Continuous (fun t : ℝ => p + t • v) := continuous_const.add
    (continuous_id.smul continuous_const)
  simpa using h.tendsto 0

def total (I : Type) [Fintype I] : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

namespace Tree
variable (T : Tree M J)

abbrev Parameters (M J : Type) := (M ⊕ J → ℝ) × ℝ

def SameCost (l : M ⊕ J → ℝ) (s : ℝ) (v : M → ℝ × ℝ) (t : ℝ)
    (z : Parameters M J) : Prop :=
  (∀ e, 0 < z.1 e) ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 ∧
  T.leaf z.2 z.1 = T.leaf s l + t • v ∧
  (∑ e, z.1 e) = ∑ e, l e ∧
  (∑ e, N (T.diff z.2 z.1 e)) = ∑ e, N (T.diff s l e)

theorem finish {l : M ⊕ J → ℝ} {s : ℝ} {v : M → ℝ × ℝ} {t : ℝ}
    {z : Parameters M J} (hl : ∀ e, 0 < l e) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (hz : ∀ e, 0 < z.1 e) (a : 0 ≤ z.2) (b : z.2 ≤ 1)
    (hc : T.leaf z.2 z.1 = T.leaf s l + t • v) (hv : T.reading force v = 0) :
    T.SameCost l s v t z := by
  have he := congrArg (T.reading force) hc
  rw [T.read_length, map_add, T.read_length, map_smul, hv, smul_zero, add_zero] at he
  refine ⟨hz, a, b, hc, he, ?_⟩
  rw [T.cost a b _ (fun e => (hz e).le), T.cost h0 h1 _ (fun e => (hl e).le), he]

theorem nearby_positive (l : M ⊕ J → ℝ) (s : ℝ) (hl : ∀ e, 0 < l e) :
    ∀ᶠ z in 𝓝 (l,s), ∀ e, 0 < z.1 e := by
  refine eventually_all.mpr (fun e => ?_)
  have hc : Continuous (fun z : Parameters M J => z.1 e) :=
    (continuous_apply e).comp continuous_fst
  exact continuousAt_const.eventually_lt hc.continuousAt (hl e)

theorem fixed_motion (l : M ⊕ J → ℝ) (s : ℝ) (hl : ∀ e, 0 < l e)
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (w : LinearMap.ker (total (M ⊕ J)))
    {U : Set (Parameters M J)} (hu : U ∈ 𝓝 (l,s)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ z ∈ U, T.SameCost l s (T.leaf s w.val) t z ∧ z.2 = s := by
  have ht : Tendsto (fun t : ℝ => (l + t • w.val,s)) (𝓝 0) (𝓝 (l,s)) :=
    (linear_path l w.val).prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (eventually_mem_set.mpr hu),
    ht.eventually (nearby_positive l s hl)] with t htu hz
  refine ⟨(l+t • w.val,s), htu, T.finish hl h0 h1 hz h0 h1 ?_ ?_, rfl⟩
  · exact (map_add _ _ _).trans (congrArg (T.leaf s l + ·) (map_smul _ _ _))
  · rw [T.read_length]
    exact w.property

theorem mixed_motion [Nonempty J] (l : M ⊕ J → ℝ) (s : ℝ) (hl : ∀ e, 0 < l e)
    (h0 : 0 < s) (h1 : s < 1) (v : LinearMap.ker (T.reading force))
    {U : Set (Parameters M J)} (hu : U ∈ 𝓝 (l,s)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ z ∈ U, T.SameCost l s v.val t z ∧ 0 < z.2 ∧ z.2 < 1 := by
  have lifts : ∀ᶠ p in 𝓝 (T.leaf s l), ∃ z ∈ U, (∀ e, 0 < z.1 e) ∧
      0 < z.2 ∧ z.2 < 1 ∧ T.leaf z.2 z.1 = p := by
    rw [← T.open_mixed s l h0 h1 hl, eventually_map]
    have lo : ∀ᶠ z in 𝓝 (l,s), 0 < z.2 :=
      continuousAt_const.eventually_lt continuous_snd.continuousAt h0
    have hi : ∀ᶠ z in 𝓝 (l,s), z.2 < 1 :=
      continuous_snd.continuousAt.eventually_lt continuousAt_const h1
    filter_upwards [eventually_mem_set.mpr hu, nearby_positive l s hl, lo, hi]
      with z hz hp a b
    exact ⟨z, hz, hp, a, b, rfl⟩
  filter_upwards [(linear_path (T.leaf s l) v.val).eventually lifts] with t ht
  obtain ⟨z,hz,hp,a,b,e⟩ := ht
  exact ⟨z,hz,T.finish hl h0.le h1.le hp a.le b.le e v.property, a,b⟩

end Tree
end Oct.Motion
