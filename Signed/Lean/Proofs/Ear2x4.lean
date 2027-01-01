import Rows2
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem segment2_4 : Complete 2 table2 seg2_4 := complete_cert [] (by decide +kernel)
end Disk
