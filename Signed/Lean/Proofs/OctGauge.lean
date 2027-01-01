import OctRelabelHome
import MotionTiltUnit

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

inductive Gauge (M : Type) where
| linear (L : (Option M → XY) →ₗ[ℝ] ℝ)
| threshold (i j : Option M)
| intrinsic (i j : Option M)

namespace Gauge

variable (D : Gauge M)

def value (D : Gauge M) (T : Mesh V) (a : Option M ↪ V) (p : V → XY) : ℝ :=
  match D with
  | .linear L => L (p ∘ a)
  | .threshold i j => bottle (base T p) (a i) (a j)
  | .intrinsic i j => base T p (a i) (a j)

theorem rename (e : Renamed T a p U b q) :
    D.value U b q = D.value T a p := by
  cases D with
  | linear L => exact congrArg L (funext e.pos)
  | threshold i j => exact e.bott i j
  | intrinsic i j => exact e.distance i j

theorem mono (same : ∀ i, q (b i) = p (a i))
    (dist : ∀ i j, base T p (a i) (a j) ≤ base U q (b i) (b j))
    (bott : ∀ i j, bottle (base T p) (a i) (a j) ≤ bottle (base U q) (b i) (b j)) :
    D.value T a p ≤ D.value U b q := by
  cases D with
  | linear L => exact (congrArg L (show q ∘ b = p ∘ a from funext same)).ge
  | threshold i j => exact bott i j
  | intrinsic i j => exact dist i j

variable [Fintype V] [Fintype M]

def reward (D : Gauge M) (a : Option M ↪ V) (T : Mesh V) : Reward T :=
  match D with
  | .linear L => Reward.static T (fun p => L (p ∘ a))
      (L.continuous_of_finiteDimensional.comp (continuous_pi (fun i => continuous_apply (a i))))
  | .threshold i j => Reward.one T (a i) (a j)
  | .intrinsic i j => Reward.intrinsic T (a i) (a j)

theorem goal : (D.reward a T).goal p = D.value T a p := by
  cases D <;> rfl

variable [DecidableEq M] [Fintype J]

/-- Only the intrinsic alternative will need a local support argument. -/
def Supports (D : Gauge M) (A : Tree M J) : Prop :=
  ∀ k (T : Mesh (Space M k)) (n : ℕ) (z : Layout M J (Fin k)), z.T = A →
    Positive T.faces (dev z.p) → z.FixedBonus T n ((D.reward (marks M k) T).smooth n)

theorem linear_support (L : (Option M → XY) →ₗ[ℝ] ℝ) :
    (linear L).Supports A := by
  intro k T n z _ _
  have r := z.fixed_linear T n L 0
  simp only [add_zero] at r
  exact r

theorem threshold_support (i j : Option M) :
    (threshold i j).Supports A :=
  fun _ T n z _ _ => z.fixed_bottle T n i j

end Gauge
end Oct.FixedType
