import Rows4
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness4_0_0 : List (List Action) := [[.bad 1536,.bad 261,.give 9 393216 131074,.bad 1536,.bad 1536,.bad 1536],[.bad 1536,.bad 2560,.bad 1280,.bad 2048,.bad 261,.give 3 917504 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 261,.give 12 393224 2359317,.bad 1792]]
#time theorem proven4_0_0 : Complete 4 table4 [(c4_0,c4_6),(c4_1,c4_2),(c4_1,c4_9)] := complete_cert witness4_0_0 (by decide +kernel)
theorem segment4_0 : Complete 4 table4 seg4_0 := proven4_0_0
end Disk
