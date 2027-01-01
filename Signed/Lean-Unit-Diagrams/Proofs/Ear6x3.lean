import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_3_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 261,.give 20 917512 131072,.bad 1536],[.bad 1536,.bad 1536,.bad 261,.bad 261,.give 33 131080 131074,.bad 1536],[.bad 1536,.bad 1536,.bad 261,.bad 261,.give 37 917506 131074,.bad 1536],[.bad 261,.give 8 917504 1835021,.bad 1536,.bad 1536,.bad 261,.bad 261],[.give 14 131080 131072,.bad 1536,.bad 1536,.bad 1536,.bad 261,.bad 261]]
#time theorem proven6_3_0 : Complete 6 table6 [(c6_6,c6_3),(c6_6,c6_10),(c6_6,c6_17),(c6_7,c6_2),(c6_7,c6_4)] := complete_cert witness6_3_0 (by decide +kernel)
theorem segment6_3 : Complete 6 table6 seg6_3 := proven6_3_0
end Disk
