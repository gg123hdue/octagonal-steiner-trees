import BridgeRoot
import MarkedMinimum
/-! Combinatorial embedding and finite face partitions of regular edges. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked

variable {M J X W : Type} {D : Complex W}

/-- The embedding concerns points of the abstract disk, even when its
development has coincident sheets. -/
structure Embedded (T : Topology M J) (lift : Node M J → X)
    (γ : M ⊕ J → ℝ → X) : Prop where
  nodes : Function.Injective lift
  free : ∀ e a, a ∈ Set.Ioo (0:ℝ) 1 → ∀ i, γ e a ≠ lift i
  disjoint : ∀ e f, e ≠ f → ∀ a b, a ∈ Set.Ioo (0:ℝ) 1 →
    b ∈ Set.Ioo (0:ℝ) 1 → γ e a ≠ γ f b

/-- A finite closed-interval subdivision, in the original parametrization. -/
inductive Split (γ : ℝ → Point D) : ℝ → ℝ → List (ℝ × ℝ × Face D) → Prop
  | nil (a : ℝ) : Split γ a a []
  | cons {a b c : ℝ} {F : Face D} {L : List (ℝ × ℝ × Face D)}
      (inc : a < b) (sub : ∀ u ∈ Set.Icc a b, γ u ∈ panel D F)
      (tail : Split γ b c L) : Split γ a c ((a,b,F)::L)

namespace Split
variable {γ : ℝ → Point D} {a b c : ℝ} {L L' : List (ℝ × ℝ × Face D)}

theorem append (p : Split γ a b L) (q : Split γ b c L') :
    Split γ a c (L ++ L') := by
  induction p with
  | nil => exact q
  | cons h s _ ih => exact .cons h s (ih q)

theorem le (p : Split γ a b L) : a ≤ b := by
  induction p with
  | nil => exact le_rfl
  | cons h _ _ ih => exact h.le.trans ih

end Split

end Oct.Bridge.Rooted
