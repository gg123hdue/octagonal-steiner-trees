import Rows4
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem segment4_5 : Complete 4 table4 seg4_5 := complete_cert [] (by decide +kernel)
end Disk
