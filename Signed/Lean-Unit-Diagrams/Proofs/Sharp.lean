import Classification
import Measured
open Std Lean.Grind
set_option autoImplicit false
namespace Disk
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

attribute [local instance] Semiring.natCast Ring.intCast

theorem unit_bound {a b : Branch} {k e : Nat} {u v : R}
    (hr : r*r=2) (hp : 0≤r) (mode : k<8)
    (d : Diagram r s t k a b e u v) :
    allowance r a b ≤ buildCost r s k a b e u v ∧
    (buildCost r s k a b e u v = allowance r a b →
       s=1 ∧ Pattern k a b e ∧ buildCost r s k a b e u v = 5 * (28+4*r)) :=
  from_lock (exhaustive hr hp mode) d
#print axioms Disk.unit_bound

end Disk
