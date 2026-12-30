import Rows4
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness4_3_0 : List (List Action) := [[.bad 1536,.bad 1280,.bad 2560,.bad 261,.bad 261,.give 7 131080 131072],[.bad 1536,.bad 1536,.bad 261,.bad 261,.bad 261,.give 15 917512 131072]]
#time theorem proven4_3_0 : Complete 4 table4 [(c4_6,c4_2),(c4_6,c4_9)] := complete_cert witness4_3_0 (by decide +kernel)
theorem segment4_3 : Complete 4 table4 seg4_3 := proven4_3_0
end Disk
