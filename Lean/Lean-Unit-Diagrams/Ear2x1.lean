import Rows2
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness2_1_0 : List (List Action) := [[.bad 260,.bad 260,.give 3 131072 131072,.bad 1280,.bad 1280,.bad 1024]]
#time theorem proven2_1_0 : Complete 2 table2 [(c2_2,c2_0)] := complete_cert witness2_1_0 (by decide +kernel)
theorem segment2_1 : Complete 2 table2 seg2_1 := proven2_1_0
end Disk
