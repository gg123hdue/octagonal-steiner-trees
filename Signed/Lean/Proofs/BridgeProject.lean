import BridgeBoundary
import BridgeBar
/- The geometric-to-algebraic reduction. -/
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

/-- Input to the terminal, discrete part of the reduction. A pure tree
is cut at the edge joining a cherry to the rest. Data are in the original
global chart. The lower side-of-cut hypotheses concern proper components,
including the two halves at the cut itself. -/
structure Physical (f : Frame r s k) (t : R) (x y : Tree R) : Prop where
  mode : Parameters r s t k
  left : x.Pure f true
  right : y.Pure f false
  cherry : x.count=2
  rest : 2≤y.count
  colour : x.col=y.col
  rod : ∃ c : R, 0<c ∧ (y.root f).minus (x.root f) = arm x.col c
  edge : Boundary r t k x y
  lowX : Lower f (x.count+y.count) (total f x y) x (wire f x y)
  lowY : Lower f (x.count+y.count) (total f x y) y (wire f x y)

theorem Physical.project (h : Physical f t x y)
    (bound : Budget r (x.count+y.count) (total f x y)) :
    ∃ L U, Diagram r s t k L U (jump x y) (x.rawCost r) (y.rawCost r) ∧
      buildCost r s k L U (jump x y) (x.rawCost r) (y.rawCost r) = total f x y ∧
      (unpack (full k L U (jump x y))).map (ev r s) = localView f x y ∧
      Placed f true x L ∧ Placed f false y U := by
  obtain ⟨adj,last,bx,by'⟩ := h.edge.blocks
  obtain ⟨lx,ly,step⟩ := Tree.adjacent_join (l:=x) (u:=y) adj
  obtain ⟨c,hc,rod⟩ := h.rod
  have positive : 0<wire f x y := by
    rw [measured_wire rod hc];exact strict_fee h.mode.square h.mode.positive hc _
  obtain ⟨L,pl,ml,bl⟩ := assemble h.mode bound h.left lx h.lowX positive bx
  obtain ⟨U,pu,mu,bu⟩ := assemble h.mode bound h.right ly h.lowY positive by'
  have e : Eligible L U = true := by
    simp [Eligible,pl.size,pu.size,pl.colour,pu.colour,h.cherry,h.colour,h.rest]
  have a := (remaining bound h.left h.lowX pl bl).1
  have b := (remaining bound h.right h.lowY pu bu).1
  obtain ⟨z,co⟩ := bridge_length h.mode.square h.left pl pu step rod
  rw [←measured_wire rod hc] at co
  have cost : buildCost r s k L U (jump x y) (x.rawCost r) (y.rawCost r) = total f x y := by
    rw [buildCost,co,total_value h.left h.right]
  have shift := (actual_step step true).1
  exact ⟨L,U,⟨bl,bu,h.mode.phased,e,shift,bridge_close pl pu step last,
    bridge_tests z positive co rfl rfl a b⟩,cost,
    match_full h.mode.square step pl pu ml mu,pl,pu⟩

end Oct.Bridge
