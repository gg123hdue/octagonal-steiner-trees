import Rows0
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem segment0_4 : Complete 0 table0 seg0_4 := complete_cert [] (by decide +kernel)
end Disk
