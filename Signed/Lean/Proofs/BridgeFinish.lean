import BridgeModel
import Diagram
/- The searched alternative on a physical drawing, with no cardinality cut-off. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}


variable {k : Nat} {f : Frame r s k} {x y : Tree R}

/-- From one physical triangulation and pure drawing to a rigid model.
The proof includes phase selection, all search projections and every rod. -/
theorem Physical.six_or_strict (h : Physical f t x y) :
    ((x.count+y.count:Nat)-(1:R))*(28+4*r) < total f x y ∨
    (s=1 ∧ (k=6 ∨ k=7) ∧ x.count+y.count=6 ∧
      total f x y = 5*(28+4*r) ∧ ExactModel r k (localView f x y)) := by
  by_cases hi : ((x.count+y.count:Nat)-(1:R))*(28+4*r) < total f x y
  · exact .inl hi
  have low : Budget r (x.count+y.count) (total f x y) := by unfold Budget;grind
  obtain ⟨L,U,d,cost,im,pl,pu⟩ := h.project low
  have q := Disk.six_or_strict h.mode.square h.mode.positive h.mode.bound d
  rcases q with strict|⟨hs,hk,six,_,eq,recovered⟩
  · rw [allowance,pl.size,pu.size,cost] at strict
    exact False.elim (hi strict)
  · rw [pl.size,pu.size] at six
    exact .inr ⟨hs,hk,six,cost.symm.trans eq,exact_model h.mode.square hs im recovered⟩

theorem Physical.bound (h : Physical f t x y) :
    ((x.count+y.count:Nat)-(1:R))*(28+4*r) ≤ total f x y := by
  rcases h.six_or_strict with strict|⟨_,_,n,c,_⟩
  · exact le_of_lt strict
  · rw [n,c];grind

end Oct.Bridge
