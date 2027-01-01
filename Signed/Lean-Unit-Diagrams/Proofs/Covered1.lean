import Cut1x0
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
theorem screened1 : Thin 1 table1 table1 links1 :=
  (thinUnion thin1_0 thin1_1)
end Disk
