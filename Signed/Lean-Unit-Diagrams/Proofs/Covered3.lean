import Cut3x0
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem screened3 : Thin 3 table3 table3 links3 :=
  (thinUnion thin3_0 (thinUnion thin3_1 thin3_2))
end Disk
