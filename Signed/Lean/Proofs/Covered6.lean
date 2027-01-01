import Cut6x0
import Cut6x1
import Cut6x2
import Cut6x3
import Cut6x4
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem screened6 : Thin 6 table6 table6 links6 :=
  (thinUnion (thinUnion (thinUnion (thinUnion thin6_0 (thinUnion thin6_1 thin6_2)) (thinUnion thin6_3 (thinUnion thin6_4 thin6_5))) (thinUnion (thinUnion thin6_6 (thinUnion thin6_7 thin6_8)) (thinUnion thin6_9 (thinUnion thin6_10 thin6_11)))) (thinUnion (thinUnion (thinUnion thin6_12 (thinUnion thin6_13 thin6_14)) (thinUnion thin6_15 (thinUnion thin6_16 thin6_17))) (thinUnion (thinUnion thin6_18 (thinUnion thin6_19 thin6_20)) (thinUnion (thinUnion thin6_21 thin6_22) (thinUnion thin6_23 thin6_24)))))
end Disk
