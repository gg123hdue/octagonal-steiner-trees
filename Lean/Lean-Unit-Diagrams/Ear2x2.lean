import Rows2
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness2_2_0 : List (List Action) := [[.bad 260,.bad 260,.bad 260,.give 5 131072 131072,.bad 1024,.bad 1280],[.bad 260,.give 6 131072 131072,.bad 1280,.bad 1280,.bad 260,.bad 260]]
#time theorem proven2_2_0 : Complete 2 table2 [(c2_4,c2_0),(c2_5,c2_2)] := complete_cert witness2_2_0 (by decide +kernel)
theorem segment2_2 : Complete 2 table2 seg2_2 := proven2_2_0
end Disk
