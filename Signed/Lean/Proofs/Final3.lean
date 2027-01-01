import Rows3
import Finish
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def exitHints3 : List (List Nat) := [[0,0,0,483547764655032853337999107625121030972155368437503015745003402282837961632514309,0,0],[0,0,0,0,1897137590064188653188959383591060773625173551008790133247496121862438960024912896,0],[0,0,0,0,0,483547764655032853337999107625121030972155368452978494272589630252556230047432965]]
theorem starts3 : Seeds 3 table3 :=
  seeds_cert (by decide +kernel)
#time theorem ends3 : Scanned 3 table3 table3 :=
  allLeft_sound exitHints3 (by decide +kernel)
end Disk
