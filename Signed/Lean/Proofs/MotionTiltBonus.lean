import MotionTiltUnit

/-! Concrete support lemmas for the three choices of bonus used in
fixed-topology reduction. The guard uses only the abstract boundary
cycle, even at singular states of a comparison family. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Arbor
namespace Oct.Motion.Tilt.Reward

variable {V M J K : Type} [DecidableEq V] [Fintype M]

def marks (T : Mesh V) (a : Option M ↪ V)
    (L : (Option M → XY) →ₗ[ℝ] ℝ) (b : ℝ := 0) : Reward T :=
  static T (fun p => L (p ∘ a) + b)
    ((L.continuous_of_finiteDimensional.comp (continuous_pi fun i =>
      continuous_apply (a i))).add continuous_const)

def guard [Fintype V] (T : Mesh V) (A : Finset V) (h : 1 < A.card)
    (c : T.Cycle) : Reward T :=
  tests T (Guard.tests A c.r) (Guard.nonempty h c.r)

variable [DecidableEq M] [DecidableEq K] [Fintype J] [Fintype K]
    (T : Mesh (Labels M K)) (n : ℕ) (z : Layout M J K)

theorem linear_support (L : (Labels M K → XY) →ₗ[ℝ] ℝ) (b : ℝ) :
    z.FixedBonus T n ((linear T L b).smooth n) := by
  left
  intro v _
  refine ⟨L v,Filter.Eventually.of_forall fun t => ?_⟩
  change L z.p + b + t * L v ≤ L (z.p + t • v) + b
  rw [map_add,map_smul,smul_eq_mul]
  linarith

omit [Fintype K] in
theorem marks_support (L : (Option M → XY) →ₗ[ℝ] ℝ) (b : ℝ) :
    z.FixedBonus T n ((marks T (chosen M K) L b).smooth n) :=
  z.fixed_linear T n L b

theorem one_support (i j : Option M) :
    z.FixedBonus T n ((one T (.inl i) (.inl j)).smooth n) :=
  z.fixed_bottle T n i j

theorem guard_support (h : 1 < (marked M K).card) {c : T.Cycle} (ex : T.ExactSides c) :
    z.FixedBonus T n ((guard T (marked M K) h c).smooth n) :=
  z.fixed_guard T n ex (Guard.nonempty h c.r)

end Oct.Motion.Tilt.Reward
