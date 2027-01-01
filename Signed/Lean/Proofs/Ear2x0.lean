import Rows2
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness2_0_0 : List (List Action) := [[.bad 2304,.bad 1024,.bad 1024,.bad 260,.give 4 131072 131072,.bad 1280]]
#time theorem proven2_0_0 : Complete 2 table2 [(c2_0,c2_1)] := complete_cert witness2_0_0 (by decide +kernel)
theorem segment2_0 : Complete 2 table2 seg2_0 := proven2_0_0
end Disk
