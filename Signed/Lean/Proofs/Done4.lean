import Ear4x0
import Ear4x1
import Ear4x2
import Ear4x3
import Ear4x4
import Ear4x5
import Ear4x6
import Ear4x7
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem done4 : Complete 4 table4 links4 :=
  (complete_union (complete_union (complete_union segment4_0 segment4_1) (complete_union segment4_2 segment4_3)) (complete_union (complete_union segment4_4 segment4_5) (complete_union segment4_6 segment4_7)))
end Disk
