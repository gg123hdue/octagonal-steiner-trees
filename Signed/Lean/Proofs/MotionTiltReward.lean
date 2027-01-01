import MotionTiltMetric
import MotionTiltMax

/-! Three fixed secondary objectives and their joint limits. The
unperturbed static class also covers a fixed intrinsic octagonal
distance. For that choice the rank step requires a separate support. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.MST Filter
open scoped Topology
namespace Oct.Motion.Tilt

variable {V : Type} {ι : Type*} {l : Filter ι}

theorem least_limit [Finite V] {C : ι → V → V → ℝ} {B : V → V → ℝ}
    {S : Finset (V × V)} (h : S.Nonempty)
    (lim : ∀ x y, Tendsto (fun i => C i x y) l (𝓝 (B x y))) :
    Tendsto (fun i => least (C i) S h) l (𝓝 (least B S h)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have near : ∀ᶠ i in l, ∀ x y, -ε < C i x y - B x y ∧ C i x y - B x y < ε := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    filter_upwards [Metric.tendsto_nhds.mp (lim x y) ε he] with i hi
    rwa [Real.dist_eq,abs_lt] at hi
  filter_upwards [near] with i hi
  obtain ⟨x,hx,u⟩ := least_eq (C i) h
  obtain ⟨y,hy,v⟩ := least_eq B h
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith only [u,least_le (h:=h) B x hx,(hi x.1 x.2).1]
  · linarith only [v,least_le (h:=h) (C i) y hy,(hi y.1 y.2).2]

variable [DecidableEq V]

structure Reward (T : Mesh V) where
  goal : (V → XY) → ℝ
  smooth : ℕ → (V → XY) → ℝ
  mono : ∀ n p, goal p ≤ smooth n p
  cont : Continuous goal
  cont_smooth : ∀ n, Continuous (smooth n)
  joint : ∀ p, Tendsto (fun w : ℕ × (V → XY) => smooth w.1 w.2)
    (atTop ×ˢ 𝓝 p) (𝓝 (goal p))

namespace Reward
variable {T : Mesh V} (D : Reward T)

theorem converges {j : ι → ℕ} {q : ι → V → XY} {p : V → XY}
    (hj : Tendsto j l atTop) (hq : Tendsto q l (𝓝 p)) :
    Tendsto (fun i => D.smooth (j i) (q i)) l (𝓝 (D.goal p)) :=
  (D.joint p).comp (hj.prodMk hq)

variable (T)

def static (f : (V → XY) → ℝ) (hf : Continuous f) : Reward T where
  goal := f
  smooth _ := f
  mono _ _ := le_rfl
  cont := hf
  cont_smooth _ := hf
  joint p := (hf.tendsto p).comp tendsto_snd

variable [Fintype V]

def linear (L : (V → XY) →ₗ[ℝ] ℝ) (b : ℝ := 0) : Reward T :=
  static T (fun a => L a + b) (L.continuous_of_finiteDimensional.add continuous_const)

def intrinsic (x y : V) : Reward T :=
  static T (fun a => base T a x y)
    (continuous_iff_continuousAt.mpr fun _ =>
      T.oct_limit tendsto_id tendsto_const_nhds tendsto_const_nhds)

def one (x y : V) : Reward T where
  goal a := bottle (base T a) x y
  smooth n a := bottle (T.delta n a) x y
  mono n a := bottle_compare T n a x y
  cont := bottle_cont T x y
  cont_smooth n := bottle_smooth T n x y
  joint _ := bottle_joint T x y tendsto_fst tendsto_snd

def tests (S : Finset (V × V)) (h : S.Nonempty) : Reward T where
  goal a := least (bottle (base T a)) S h
  smooth n a := least (bottle (T.delta n a)) S h
  mono n a := least_compare h (fun e _ => bottle_compare T n a e.1 e.2)
  cont := continuous_iff_continuousAt.mpr fun a =>
    least_limit h (fun x y => (bottle_cont T x y).tendsto a)
  cont_smooth n := continuous_iff_continuousAt.mpr fun a =>
    least_limit h (fun x y => (bottle_smooth T n x y).tendsto a)
  joint _ := least_limit h (fun x y => bottle_joint T x y tendsto_fst tendsto_snd)

theorem guard_pos {p : V → XY} (hp : Positive T.faces (Mesh.placement p))
    {A : Finset V} {r : V → ℕ} (h : (Guard.tests A r).Nonempty) :
    0 < (tests T _ h).goal p := by
  obtain ⟨⟨x,y⟩,hy,e⟩ := least_eq (bottle (base T p)) h
  change 0 < least (bottle (base T p)) _ h
  rw [e]
  apply bottle_positive _ (Guard.mem_tests.mp hy).2.1
  intro i j ne
  exact lt_of_le_of_ne (T.polygon.joined (Mesh.placement p) _ _).nonneg
    (fun eq => ne (T.at_inj ((T.polygon.dist_zero hp _ _).mp eq.symm)))

end Reward
end Oct.Motion.Tilt
