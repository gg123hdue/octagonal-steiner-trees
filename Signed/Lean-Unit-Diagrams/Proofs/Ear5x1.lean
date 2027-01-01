import Rows5
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem segment5_1 : Complete 5 table5 seg5_1 := complete_cert [] (by decide +kernel)
end Disk
