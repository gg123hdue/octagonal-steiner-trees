import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem segment6_18 : Complete 6 table6 seg6_18 := complete_cert [] (by decide +kernel)
end Disk
