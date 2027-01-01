import MotionTiltChoice

/-! Saturation at every cluster point. The secondary bound is
pointwise: its loss can never exceed eps n. There is no need for
a separate uniform error estimate for an auxiliary objective. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.MST Filter
open scoped Topology
namespace Oct.Motion.Tilt

variable {V : Type} [DecidableEq V] [Fintype V]
    {T : Mesh V} {α : ℝ} {s : Finset V} (D : Reward T)
    {p : V → XY} {d : ℝ} {n : ℕ}

theorem quantitative (ha : 0 ≤ α)
    (budget : α * price (base T p) s ≤ 1)
    (best : 1 + eps n * d ≤ objective s α n D p) :
    d - eps n ≤ D.smooth n p := by
  refine reward_lower budget ?_ best
  rw [mul_left_comm (kappa n)]
  exact mul_le_mul_of_nonneg_left (compare T s n p).2 ha

variable {ι : Type*} {l : Filter ι} {j : ι → ℕ} {q : ι → V → XY}

theorem objective_limit (s : Finset V) (α : ℝ)
    (hj : Tendsto j l atTop) (hq : Tendsto q l (𝓝 p)) :
    Tendsto (fun i => objective s α (j i) D (q i)) l (𝓝 (α * price (base T p) s)) := by
  have a := (price_joint T s hj hq).const_mul α
  have b := (eps_zero.comp hj).mul (D.converges hj hq)
  rw [zero_mul] at b
  simpa only [add_zero,objective,Function.comp_apply] using a.add b

theorem saturation [l.NeBot] (ha : 0 ≤ α)
    (hj : Tendsto j l atTop) (hq : Tendsto q l (𝓝 p))
    (budget : ∀ᶠ i in l, α * price (base T (q i)) s ≤ 1)
    (best : ∀ᶠ i in l, 1 + eps (j i) * d ≤ objective s α (j i) D (q i)) :
    α * price (base T p) s = 1 ∧ d ≤ D.goal p := by
  have low := (tendsto_const_nhds : Tendsto (fun _ => (1:ℝ)) l (𝓝 1)).add ((eps_zero.comp hj).mul_const d)
  have reward := (tendsto_const_nhds : Tendsto (fun _ => d) l (𝓝 d)).sub (eps_zero.comp hj)
  rw [zero_mul,add_zero] at low
  rw [sub_zero] at reward
  refine ⟨le_antisymm ?_ (le_of_tendsto_of_tendsto low (objective_limit D s α hj hq) best),?_⟩
  · exact le_of_tendsto ((((price_cont T s).tendsto p).comp hq).const_mul α) budget
  · exact le_of_tendsto_of_tendsto reward (D.converges hj hq)
      ((budget.and best).mono fun _ h => quantitative D ha h.1 h.2)

theorem reward_exact [l.NeBot] (ha : 0 ≤ α)
    (hj : Tendsto j l atTop) (hq : Tendsto q l (𝓝 p))
    (budget : ∀ᶠ i in l, α * price (base T (q i)) s ≤ 1)
    (best : ∀ᶠ i in l, 1 + eps (j i) * d ≤ objective s α (j i) D (q i))
    (optimal : α * price (base T p) s = 1 → D.goal p ≤ d) :
    α * price (base T p) s = 1 ∧ D.goal p = d := by
  obtain ⟨eq,ge⟩ := saturation D ha hj hq budget best
  exact ⟨eq,le_antisymm (optimal eq) ge⟩

end Oct.Motion.Tilt
