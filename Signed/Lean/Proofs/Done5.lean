import Ear5x0
import Ear5x1
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem done5 : Complete 5 table5 links5 :=
  (complete_union segment5_0 segment5_1)
end Disk
