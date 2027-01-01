import MotionBalance
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The mixed parameter. Instead of choosing a continuously varying minor,
we use the strict inverse function theorem on the square map
(lengths, parameter) ↦ relative leaf coordinates. -/

set_option autoImplicit false
noncomputable section
open Filter Module
open scoped Topology
namespace Oct.Motion

section Local

variable {L X : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ L] [FiniteDimensional ℝ X] [CompleteSpace L]

theorem open_parameters (A : ℝ → L →ₗ[ℝ] X) (C : L →ₗ[ℝ] X)
    (s : ℝ) (l : L) (hA : Function.Injective (A s))
    (he : ∀ t x, A t x = A s x + (t-s) • C x)
    (hsize : finrank ℝ L + 1 = finrank ℝ X)
    (F : X →ₗ[ℝ] ℝ) (hker : ∀ x, F (A s x) = 0) (htrans : F (C l) ≠ 0) :
    map (fun z : L × ℝ => A z.2 z.1) (𝓝 (l,s)) = 𝓝 (A s l) := by
  let P := ContinuousLinearMap.fst ℝ L ℝ
  let Q := ContinuousLinearMap.snd ℝ L ℝ
  let a := (A s).toContinuousLinearMap.comp P
  let c := C.toContinuousLinearMap.comp P
  let D := a + Q.smulRight (C l)
  have hd : HasStrictFDerivAt (fun z : L × ℝ => A z.2 z.1) D (l,s) := by
    have k := (a.hasStrictFDerivAt (x := (l,s))).add
      ((Q.hasStrictFDerivAt.sub_const s).smul c.hasStrictFDerivAt)
    have eq : (fun z : L × ℝ => A z.2 z.1) =
        (a : L × ℝ → X) + (fun z => Q z - s) • (c : L × ℝ → X) := by
      funext z
      exact he _ _
    rw [eq]
    change HasStrictFDerivAt _ (a + ((s-s) • c + Q.smulRight (C l))) (l,s) at k
    simpa only [sub_self, zero_smul, zero_add] using k
  have inj : Function.Injective D := by
    intro x y heq
    have k : A s x.1 + x.2 • C l = A s y.1 + y.2 • C l := heq
    have h := congrArg F k
    simp only [map_add, hker, map_smul, smul_eq_mul, zero_add] at h
    have hs : x.2 = y.2 := mul_right_cancel₀ htrans h
    rw [hs] at k
    exact Prod.ext (hA (add_right_cancel k)) hs
  let E := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap inj
    (by simpa only [finrank_prod, finrank_self] using hsize)).toContinuousLinearEquiv
  have de : HasStrictFDerivAt (fun z : L × ℝ => A z.2 z.1)
      (E : (L × ℝ) →L[ℝ] X) (l,s) := hd
  exact de.map_nhds_eq_of_equiv

end Local

namespace Tree

variable {M J : Type} [Fintype M] [Fintype J] (T : Tree M J)

theorem open_mixed [Nonempty J] (s : ℝ) (l : M ⊕ J → ℝ)
    (h0 : 0 < s) (h1 : s < 1) (h : ∀ e, 0 < l e) :
    map (fun z : (M ⊕ J → ℝ) × ℝ => T.leaf z.2 z.1) (𝓝 (l,s)) = 𝓝 (T.leaf s l) := by
  apply open_parameters T.leaf (T.leaf 1 - T.leaf 0) s l (T.leaf_injective h0.le h1.le)
    (fun t x => T.leaf_affine s t x) _ (T.reading (normal s)) _ (T.transverse s l h)
  · simp only [finrank_pi, finrank_pi_fintype, finrank_prod, finrank_self]
    simpa [mul_comm] using T.edge_count
  · intro x
    simp [T.read_normal]

end Tree
end Oct.Motion
