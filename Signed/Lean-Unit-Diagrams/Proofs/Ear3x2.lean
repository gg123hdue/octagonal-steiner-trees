import Rows3
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem segment3_2 : Complete 3 table3 seg3_2 := complete_cert [] (by decide +kernel)
end Disk
