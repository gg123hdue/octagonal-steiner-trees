import Rows4
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness4_1_0 : List (List Action) := [[.bad 264,.give 4 917504 131072,.bad 1536,.bad 1280,.bad 1280,.bad 261],[.give 6 393216 131079,.bad 1536,.bad 1536,.bad 1536,.bad 261,.bad 1536],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.give 8 393224 131079],[.bad 1792,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.pressure 289],[.bad 1536,.bad 2560,.give 10 393224 131079,.bad 1536,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.give 13 131080 131074,.bad 1536,.bad 1536,.bad 1536]]
#time theorem proven4_1_0 : Complete 4 table4 [(c4_2,c4_0),(c4_2,c4_3),(c4_2,c4_5),(c4_2,c4_14),(c4_3,c4_4),(c4_3,c4_6)] := complete_cert witness4_1_0 (by decide +kernel)
theorem segment4_1 : Complete 4 table4 seg4_1 := proven4_1_0
end Disk
