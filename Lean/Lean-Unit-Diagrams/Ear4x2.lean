import Rows4
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness4_2_0 : List (List Action) := [[.bad 1536,.bad 1280,.bad 2560,.bad 261,.bad 261,.give 5 131072 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 261,.bad 261,.give 14 917504 131074],[.bad 2560,.bad 261,.bad 261,.give 11 917512 131072,.bad 1536,.bad 1536]]
#time theorem proven4_2_0 : Complete 4 table4 [(c4_4,c4_2),(c4_4,c4_9),(c4_5,c4_1)] := complete_cert witness4_2_0 (by decide +kernel)
theorem segment4_2 : Complete 4 table4 seg4_2 := proven4_2_0
end Disk
