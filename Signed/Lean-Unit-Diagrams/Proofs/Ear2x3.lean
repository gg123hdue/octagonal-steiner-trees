import Rows2
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness2_3_0 : List (List Action) := [[.bad 1280,.bad 1280,.bad 2304,.bad 260,.give 7 131072 131072,.bad 1280],[.bad 260,.bad 263,.bad 1536,.bad 1536,.bad 1536,.give 8 131072 131072]]
#time theorem proven2_3_0 : Complete 2 table2 [(c2_6,c2_3),(c2_7,c2_6)] := complete_cert witness2_3_0 (by decide +kernel)
theorem segment2_3 : Complete 2 table2 seg2_3 := proven2_3_0
end Disk
