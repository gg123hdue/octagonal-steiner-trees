import Cut4x0
import Cut4x1
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem screened4 : Thin 4 table4 table4 links4 :=
  (thinUnion (thinUnion (thinUnion thin4_0 thin4_1) (thinUnion thin4_2 thin4_3)) (thinUnion (thinUnion thin4_4 thin4_5) (thinUnion thin4_6 thin4_7)))
end Disk
