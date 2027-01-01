import Rows3
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness3_0_0 : List (List Action) := [[.bad 1280,.bad 2304,.bad 1024,.bad 1792,.bad 260,.give 5 131072 131072],[.bad 260,.give 3 131072 131072,.bad 1280,.bad 2304,.bad 1024,.bad 1024]]
#time theorem proven3_0_0 : Complete 3 table3 [(c3_0,c3_1),(c3_1,c3_2)] := complete_cert witness3_0_0 (by decide +kernel)
theorem segment3_0 : Complete 3 table3 seg3_0 := proven3_0_0
end Disk
