import Ear6x0
import Ear6x1
import Ear6x2
import Ear6x3
import Ear6x4
import Ear6x5
import Ear6x6
import Ear6x7
import Ear6x8
import Ear6x9
import Ear6x10
import Ear6x11
import Ear6x12
import Ear6x13
import Ear6x14
import Ear6x15
import Ear6x16
import Ear6x17
import Ear6x18
import Ear6x19
import Ear6x20
import Ear6x21
import Ear6x22
import Ear6x23
import Ear6x24
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem done6 : Complete 6 table6 links6 :=
  (complete_union (complete_union (complete_union (complete_union segment6_0 (complete_union segment6_1 segment6_2)) (complete_union segment6_3 (complete_union segment6_4 segment6_5))) (complete_union (complete_union segment6_6 (complete_union segment6_7 segment6_8)) (complete_union segment6_9 (complete_union segment6_10 segment6_11)))) (complete_union (complete_union (complete_union segment6_12 (complete_union segment6_13 segment6_14)) (complete_union segment6_15 (complete_union segment6_16 segment6_17))) (complete_union (complete_union segment6_18 (complete_union segment6_19 segment6_20)) (complete_union (complete_union segment6_21 segment6_22) (complete_union segment6_23 segment6_24)))))
end Disk
