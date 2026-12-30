import Cut2x0
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem screened2 : Thin 2 table2 table2 links2 :=
  (thinUnion (thinUnion thin2_0 thin2_1) (thinUnion thin2_2 (thinUnion thin2_3 thin2_4)))
end Disk
