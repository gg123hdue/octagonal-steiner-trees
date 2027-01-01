import Rows3
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness3_1_0 : List (List Action) := [[.bad 1024,.bad 260,.bad 1792,.give 4 131072 131072,.bad 1280,.bad 1280]]
#time theorem proven3_1_0 : Complete 3 table3 [(c3_2,c3_0)] := complete_cert witness3_1_0 (by decide +kernel)
theorem segment3_1 : Complete 3 table3 seg3_1 := proven3_1_0
end Disk
