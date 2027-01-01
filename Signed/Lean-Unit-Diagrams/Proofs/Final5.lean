import Rows5
import Finish
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def exitHints5 : List (List Nat) := []
theorem starts5 : Seeds 5 table5 :=
  seeds_cert (by decide +kernel)
#time theorem ends5 : Scanned 5 table5 table5 :=
  allLeft_sound exitHints5 (by decide +kernel)
end Disk
