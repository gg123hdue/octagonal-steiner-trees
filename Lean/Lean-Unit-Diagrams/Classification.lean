import Covered0
import Done0
import Final0
import Covered1
import Done1
import Final1
import Covered2
import Done2
import Final2
import Covered3
import Done3
import Final3
import Covered4
import Done4
import Final4
import Covered5
import Done5
import Final5
import Covered6
import Done6
import Final6
import Covered7
import Done7
import Final7
open Std Lean.Grind
set_option autoImplicit false
namespace Disk
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}


/-- The two joins and their exact costs. The interpreter tested below
is independent of the certificate tables used to prove closure. -/
theorem exhaustive {k : Nat} (hr : r*r=2) (hp : 0≤r) (bound : k<8) :
    Locked r s t k := by
  have choices : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases choices with a|a|a|a|a|a|a|a <;> subst k
  · exact closed_system starts0 screened0 done0 ends0 hr hp
  · exact closed_system starts1 screened1 done1 ends1 hr hp
  · exact closed_system starts2 screened2 done2 ends2 hr hp
  · exact closed_system starts3 screened3 done3 ends3 hr hp
  · exact closed_system starts4 screened4 done4 ends4 hr hp
  · exact closed_system starts5 screened5 done5 ends5 hr hp
  · exact closed_system starts6 screened6 done6 ends6 hr hp
  · exact closed_system starts7 screened7 done7 ends7 hr hp

end Disk
