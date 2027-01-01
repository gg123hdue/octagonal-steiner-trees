import Rows5
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def hint5_0 : List (List Nat) := [[0,1856938393201285820248622336,0],[0,0,315567418211580137166734848]]
#time theorem thin5_0 : Thin 5 blk5_0 table5 seg5_0 :=
  useMatrix hint5_0 (by decide +kernel)
def hint5_1 : List (List Nat) := [[1547448661371492952676368645,0,0]]
#time theorem thin5_1 : Thin 5 blk5_1 table5 seg5_1 :=
  useMatrix hint5_1 (by decide +kernel)
end Disk
