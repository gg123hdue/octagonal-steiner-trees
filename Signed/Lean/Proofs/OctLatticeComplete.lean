import OctLatticeModel

/-!
From an intrinsic regular minimizing tree to the full angular boundary in arbitrary size.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count
open Bridge.Rooted

namespace Developed
variable {V M J : Type} [DecidableEq V] [Fintype V] [DecidableEq M] [DecidableEq J]
    [Fintype M] [Fintype J] {A : Motion.Mesh V} {p : V → Vec}
    {T : Topology M J} {lift : Node M J → A.Pt} {home : Option M ≃ Label A.faces}
    {P : Pose T} {O : Vec} {u v : Limb M J}

theorem unlimited (U : Developed A.faces (Extremal.dev p))
    (h : Bridge.Rooted.Regular T A p home lift (P.world O))
    (unit : UnitMesh A.faces (Extremal.dev p))
    (minimal : (∑ e, P.len e) ≤ Extremal.cost A.faces Finset.univ p) (best : Optimum A p)
    (many : 3 ≤ Fintype.card M) (small : tariff P ≤ Oct.alpha)
    (seated : Registered P U home O) (pair : Glued T P.ink u v) (anchor : u.root = P.pivot)
    (base : ∃ a l, u.marks ++ v.marks = a::l ∧ U.rim.key 1 = home a) :
    ∃ t, Bridge.Parameters r U.chart.s t U.chart.run ∧
      Bridge.Boundary r t U.chart.run (P.draw (Bridge.Rooted.names U home) u)
        (P.draw (Bridge.Rooted.names U home) v) := by
  obtain ⟨g⟩ := U.lens A.polygon
  obtain ⟨W,hw⟩ := U.draw g h minimal
  subst home
  obtain ⟨j,start⟩ := station_exists T (by omega)
  obtain ⟨a,l,eq,first⟩ := base
  exact W.boundary unit start (U.follows h seated.mirror) seated pair anchor ⟨l,eq⟩ first
    (h.pressure many unit minimal best) (tariff_positive P many) small
    (tariff_cost P many W.home)

end Developed

end
end Oct.Lattice
