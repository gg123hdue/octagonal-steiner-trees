import Ear0x0
import Ear0x1
import Ear0x2
import Ear0x3
import Ear0x4
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem done0 : Complete 0 table0 links0 :=
  (complete_union (complete_union segment0_0 segment0_1) (complete_union segment0_2 (complete_union segment0_3 segment0_4)))
end Disk
