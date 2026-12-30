import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem segment7_47 : Complete 7 table7 seg7_47 := complete_cert [] (by decide +kernel)
end Disk
