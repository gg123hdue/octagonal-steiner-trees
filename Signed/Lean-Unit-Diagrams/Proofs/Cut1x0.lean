import Rows1
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def hint1_0 : List (List Nat) := [[0,1547448661012330882443379712,0],[0,0,314353769953423944780481792]]
#time theorem thin1_0 : Thin 1 blk1_0 table1 seg1_0 :=
  useMatrix hint1_0 (by decide +kernel)
def hint1_1 : List (List Nat) := [[1237958929111606320756752644,0,0]]
#time theorem thin1_1 : Thin 1 blk1_1 table1 seg1_1 :=
  useMatrix hint1_1 (by decide +kernel)
end Disk
