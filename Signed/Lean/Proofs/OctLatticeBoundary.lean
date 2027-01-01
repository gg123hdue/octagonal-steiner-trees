import OctLatticeFanSum
import OctLatticeSegments
import OctLatticeDeveloped
import OctLatticeLift

/-!
A cocycle and a global angular budget replace subdisk decompositions for short turns.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked

namespace Developed
variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane} (U : Developed D p)
    {J X H : Type*} [Fintype H] [DecidableEq H] [DecidableEq X]
    {m : Label D → X} {A : Pressure.Arms X H} {z : X → ℝ × ℝ}
    (P : Pressure.Pure A m z J) {b t : ℝ}
    {x y : Bridge.Tree ℝ} {G : Bridge.Geometry r t U.chart.run}

theorem read (d : Polygon D) (h : U.rim.Grounded P G)
    (hl : x.Pure (frame U.chart.s U.chart.run) true)
    (hu : y.Pure (frame U.chart.s U.chart.run) false)
    (hc : x.col = y.col)
    (sites : x.labels++y.labels = Bridge.run U.names 1 U.rim.m)
    (rays : x.heads true++y.heads false = Bridge.run (U.rim.bearingAt P) 1 U.rim.m)
    (short : (∀ a ∈ ledger x y, a ≤ 8) ∧ closing x y ≤ 8) :
    Bridge.Read G x y := by
  apply read_short hl hu hc _ _ short (U.fans.budget d U.reg G h.size h.stars)
  · rw [h.size,funext h.labels]; exact sites
  · rw [h.size,funext h.heads]; exact rays

/-- In any size, the two label and direction walks suffice on the short-turn domain.
The vertex fans, their true start angles and their exact turn sums are all derived. -/
theorem boundary_short
    [Fintype X] (d : Polygon D) (unit : UnitMesh D p)
    (mark : ∀ i, placed D p i = z (m i))
    (lifts : ∀ i, InitialLift D p i (leafVector P i))
    (local_min : Pressure.Local A m z (labelDist D p) b)
    (hm : Function.Injective m) (hpos : 0 < b) (hb : b ≤ (7+r)/10)
    (cost : A.cost z = Pressure.aim (Label D) b)
    (hl : x.Pure (frame U.chart.s U.chart.run) true)
    (hu : y.Pure (frame U.chart.s U.chart.run) false)
    (hc : x.col = y.col)
    (sites : x.labels++y.labels = Bridge.run U.names 1 U.rim.m)
    (rays : x.heads true++y.heads false = Bridge.run (U.rim.bearingAt P) 1 U.rim.m)
    (short : (∀ a ∈ ledger x y, a ≤ 8) ∧ closing x y ≤ 8) :
    ∃ t : ℝ, Bridge.Parameters r U.chart.s t U.chart.run ∧
      Bridge.Boundary r t U.chart.run x y := by
  by_cases hr : U.chart.run < 4
  · exact ⟨_,U.endpoint_params,U.endpoint hr sites⟩
  obtain ⟨t,G,par,h⟩ := U.realize P d unit (by omega) mark
    (fun i => (lifts i).starts) local_min hm hpos hb cost
  exact ⟨t,par,.generic G (U.read P d h hl hu hc sites rays short)⟩

/-- At most eight labels, with no bound on turn sums supplied. -/
theorem boundary_eight
    [Fintype X] (d : Polygon D) (unit : UnitMesh D p)
    (mark : ∀ i, placed D p i = z (m i))
    (lifts : ∀ i, InitialLift D p i (leafVector P i))
    (local_min : Pressure.Local A m z (labelDist D p) b)
    (hm : Function.Injective m) (hpos : 0 < b) (hb : b ≤ (7+r)/10)
    (cost : A.cost z = Pressure.aim (Label D) b)
    (hl : x.Pure (frame U.chart.s U.chart.run) true)
    (hu : y.Pure (frame U.chart.s U.chart.run) false)
    (hc : x.col = y.col)
    (sites : x.labels++y.labels = Bridge.run U.names 1 U.rim.m)
    (rays : x.heads true++y.heads false = Bridge.run (U.rim.bearingAt P) 1 U.rim.m)
    (small : count D ≤ 8) :
    ∃ t : ℝ, Bridge.Parameters r U.chart.s t U.chart.run ∧
      Bridge.Boundary r t U.chart.run x y := by
  have he := congrArg List.length sites
  rw [List.length_append,Bridge.run_length] at he
  change x.count + y.count = count D at he
  exact U.boundary_short P d unit mark lifts local_min hm hpos hb cost hl hu hc sites rays
    (short_turns hl hu hc (he.le.trans small))

end Developed

end
end Oct.Lattice
