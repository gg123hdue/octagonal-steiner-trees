import Rows3
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def hint3_0 : List (List Nat) := [[0,0,0,0,1547429845620476876494603520,0],[0,0,0,0,0,1547429864067222049648673028]]
#time theorem thin3_0 : Thin 3 blk3_0 table3 seg3_0 :=
  useMatrix hint3_0 (by decide +kernel)
def hint3_1 : List (List Nat) := [[0,0,0,1547448661371486372853056768,0,0],[0,314325509326456139523687680,0,0,1856914855730053420815615232,0]]
#time theorem thin3_1 : Thin 3 blk3_1 table3 seg3_1 :=
  useMatrix hint3_1 (by decide +kernel)
def hint3_2 : List (List Nat) := [[0,0,2166413958503582833381343492,0,0,314344325292511401498247428],[1237963651191823658708763904,0,0,1547448661371486372786210048,0,0]]
#time theorem thin3_2 : Thin 3 blk3_2 table3 seg3_2 :=
  useMatrix hint3_2 (by decide +kernel)
end Disk
