import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_0_0 : List (List Action) := [[.bad 2560,.bad 1280,.bad 1280,.bad 261,.give 4 131072 131072,.bad 1536],[.bad 1536,.bad 262,.bad 1536,.give 11 131080 131087,.bad 1536,.bad 1536],[.bad 1536,.bad 1536,.bad 261,.bad 261,.pressure 277,.bad 1536],[.bad 1536,.bad 1536,.bad 261,.bad 261,.give 19 917506 393218,.bad 1536],[.bad 1536,.bad 1536,.bad 261,.bad 261,.give 26 786434 393218,.bad 1536],[.bad 1536,.bad 1536,.bad 261,.bad 261,.give 36 786434 393218,.bad 1536],[.give 5 917512 131072,.bad 1536,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.give 13 131080 131074,.bad 1536,.bad 1536,.bad 1536,.bad 261,.bad 261]]
#time theorem proven6_0_0 : Complete 6 table6 [(c6_0,c6_1),(c6_0,c6_7),(c6_0,c6_9),(c6_0,c6_10),(c6_0,c6_16),(c6_0,c6_31),(c6_1,c6_4),(c6_1,c6_11)] := complete_cert witness6_0_0 (by decide +kernel)
theorem segment6_0 : Complete 6 table6 seg6_0 := proven6_0_0
end Disk
