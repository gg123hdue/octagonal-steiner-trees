import Sharp
import Model
open Std Lean.Grind
set_option autoImplicit false
namespace Disk
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

attribute [local instance] Semiring.natCast Ring.intCast

/-- Main conditional theorem, with no cardinality cutoff. The data
of Diagram are specified in Measured, with its local tests in Lattice
and Ears. It does not assert the geometric reduction to these data. -/
theorem six_or_strict {x y : Branch} {k e : Nat} {u v : R}
    (hr : r*r=2) (hp : 0≤r) (mode : k<8)
    (d : Diagram r s t k x y e u v) :
    allowance r x y < buildCost r s k x y e u v ∨
      (s=1 ∧ (k=6 ∨ k=7) ∧
       x.rim.dirs.length + y.rim.dirs.length = 6 ∧
       buildCost r s k x y e u v = allowance r x y ∧
       buildCost r s k x y e u v = 5*(28+4*r) ∧
       IsModel r k x y e) := by
  obtain ⟨nonneg,rigid⟩ := unit_bound hr hp mode d
  by_cases strict : allowance r x y < buildCost r s k x y e u v
  · exact Or.inl strict
  · have eq : buildCost r s k x y e u v = allowance r x y := by grind
    obtain ⟨h,p,g⟩ := rigid eq
    apply Or.inr
    have mode' : k=6 ∨ k=7 := p.1.imp (fun q => q.1) (fun q => q.1)
    exact ⟨h,mode',by rw [p.2.1,p.2.2.1],eq,g,
      to_model hr (image_from_pattern d p)⟩

#print axioms Disk.six_or_strict
#print axioms Disk.both_examples

end Disk
