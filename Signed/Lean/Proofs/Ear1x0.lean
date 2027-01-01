import Rows1
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem segment1_0 : Complete 1 table1 seg1_0 := complete_cert [] (by decide +kernel)
end Disk
