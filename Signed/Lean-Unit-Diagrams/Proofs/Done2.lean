import Ear2x0
import Ear2x1
import Ear2x2
import Ear2x3
import Ear2x4
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem done2 : Complete 2 table2 links2 :=
  (complete_union (complete_union segment2_0 segment2_1) (complete_union segment2_2 (complete_union segment2_3 segment2_4)))
end Disk
