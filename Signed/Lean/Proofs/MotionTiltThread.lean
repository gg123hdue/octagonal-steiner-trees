import MotionTiltChoice
import MarkedThread

/-! Metric and fixed-state transfer through weak triangulations.
No inverse on the weak source disk is required. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Bridge.Rooted
open Oct.Extremal (dev)
namespace Oct.Motion.Tilt

variable {V : Type} [DecidableEq V] {T U : Mesh V} {p : V → XY}

def Compatible (D : ∀ T : Mesh V, Reward T) : Prop :=
  ∀ (T U : Mesh V) (p : V → XY), Thread T.faces U.faces p →
    (D U).goal p = (D T).goal p ∧ ∀ n, (D U).smooth n p = (D T).smooth n p

theorem thread_base (h : Thread T.faces U.faces p) : base U p = base T p := by
  funext i j
  exact h.same.metric rail_id (T.idx i) (T.idx j)

theorem thread_delta (h : Thread T.faces U.faces p) (n : ℕ) : U.delta n p = T.delta n p := by
  funext i j
  exact h.same.metric (rail_rounded n) (T.idx i) (T.idx j)

theorem Compatible.objective_eq {D : ∀ T : Mesh V, Reward T} (ok : Compatible D)
    (h : Thread T.faces U.faces p) (s : Finset V) (α : ℝ) (n : ℕ) :
    objective s α n (D U) p = objective s α n (D T) p := by
  rw [objective,objective,thread_delta h,(ok T U p h).2 n]

variable {M J : Type} [Fintype M] [Fintype J] {A : Tree M J} {a : Option M ↪ V}
    {s : ℝ} {l : M ⊕ J → ℝ} {Y : Tree.Node M J → T.Pt}

theorem thread_frozen (h : Thread T.faces U.faces p) (valid : Valid U.faces (dev p))
    (old : Frozen A T a p s l Y) :
    ∃ Z, Frozen A U a p s l Z := by
  obtain ⟨Z,hz⟩ := h.carry (Carried.of_fixed old.toFixed)
  have z : Carried A U.faces (U.idx ∘ a) p s l Z := hz
  exact ⟨Z,z.to_fixed,old.lo,old.hi,old.nonneg,old.one,valid,old.cap⟩

end Oct.Motion.Tilt
