import Ear1x0
import Ear1x1
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem done1 : Complete 1 table1 links1 :=
  (complete_union segment1_0 segment1_1)
end Disk
