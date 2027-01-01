import MotionContinuum
import MotionGuard

/-! Joint variation of a finite label array and of the norm. No
simplicity or positivity assumption on the limiting disk is used. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.MST Filter
open scoped Topology
namespace Oct.Motion.Tilt

variable {V : Type} [DecidableEq V] (T : Mesh V)

def base (p : V → XY) (i j : V) : ℝ := T.oct p (T.atLabel i) (T.atLabel j)

theorem base_symm (p : V → XY) (i j : V) : base T p i j = base T p j i :=
  T.oct_symm p _ _

theorem smooth_symm (n : ℕ) (p : V → XY) (i j : V) :
    T.delta n p i j = T.delta n p j i := (T.reaches n p _ _).comm

variable [Fintype V]

theorem compare (s : Finset V) (n : ℕ) (p : V → XY) :
    price (base T p) s ≤ price (T.delta n p) s ∧
    price (T.delta n p) s ≤ kappa n * price (base T p) s := by
  have joined : ConnectedMarks (panel T.faces) (develop T.faces (Mesh.placement p)) T.atLabel :=
    fun i j => T.polygon.joined _ _ _
  exact joined.squeeze s n

theorem price_cont (s : Finset V) :
    Continuous (fun p => price (base T p) s) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact price_limit (base_symm T p) (fun q => base_symm T q)
    (fun i j => T.oct_limit tendsto_id tendsto_const_nhds tendsto_const_nhds) s

theorem smooth_cont (s : Finset V) (n : ℕ) :
    Continuous (fun p => price (T.delta n p) s) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact price_limit (smooth_symm T n p) (fun q => smooth_symm T n q)
    (fun i j => T.delta_cont n p i j) s

variable {ι : Type*} {l : Filter ι} {j : ι → ℕ} {q : ι → V → XY} {p : V → XY}

theorem price_joint (s : Finset V) (hj : Tendsto j l atTop) (hq : Tendsto q l (𝓝 p)) :
    Tendsto (fun i => price (T.delta (j i) (q i)) s) l (𝓝 (price (base T p) s)) := by
  have lo := ((price_cont T s).tendsto p).comp hq
  have hi := (kappa_one.comp hj).mul lo
  rw [one_mul] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    (fun i => (compare T s _ _).1) (fun i => (compare T s _ _).2)

omit [Fintype V] in
theorem pair {d : V → V → ℝ} (sym : ∀ i j, d i j = d j i) (x y : V) :
    price d {x,y} = bottle d x y := mass_pair (bottle_ultra sym) _ _

theorem bottle_compare (n : ℕ) (p : V → XY) (x y : V) :
    bottle (base T p) x y ≤ bottle (T.delta n p) x y := by
  rw [← pair (base_symm T p),← pair (smooth_symm T n p)]
  exact (compare T _ n p).1

theorem bottle_cont (x y : V) : Continuous (fun a => bottle (base T a) x y) := by
  simpa only [pair (base_symm T _)] using price_cont T {x,y}

theorem bottle_smooth (n : ℕ) (x y : V) :
    Continuous (fun a => bottle (T.delta n a) x y) := by
  simpa only [pair (smooth_symm T n _)] using smooth_cont T {x,y} n

theorem bottle_joint (x y : V) (hj : Tendsto j l atTop) (hq : Tendsto q l (𝓝 p)) :
    Tendsto (fun i => bottle (T.delta (j i) (q i)) x y) l (𝓝 (bottle (base T p) x y)) := by
  simpa only [pair (base_symm T _),pair (smooth_symm T _ _)] using
    price_joint T {x,y} hj hq

end Oct.Motion.Tilt
