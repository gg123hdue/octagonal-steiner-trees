import Ear3x0
import Ear3x1
import Ear3x2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem done3 : Complete 3 table3 links3 :=
  (complete_union segment3_0 (complete_union segment3_1 segment3_2))
end Disk
