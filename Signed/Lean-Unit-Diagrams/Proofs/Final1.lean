import Rows1
import Finish
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def exitHints1 : List (List Nat) := []
theorem starts1 : Seeds 1 table1 :=
  seeds_cert (by decide +kernel)
#time theorem ends1 : Scanned 1 table1 table1 :=
  allLeft_sound exitHints1 (by decide +kernel)
end Disk
