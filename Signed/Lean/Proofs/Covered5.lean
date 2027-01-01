import Cut5x0
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem screened5 : Thin 5 table5 table5 links5 :=
  (thinUnion thin5_0 thin5_1)
end Disk
