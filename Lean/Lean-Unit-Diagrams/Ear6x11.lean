import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_11_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.give 34 131080 131072,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 261,.give 38 917504 131072,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.give 44 131080 131072,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.pressure 12802,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.give 45 917506 393216,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 261,.give 46 917504 131072,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2562,.give 48 917506 131074,.bad 1536]]
#time theorem proven6_11_0 : Complete 6 table6 [(c6_23,c6_1),(c6_23,c6_3),(c6_23,c6_7),(c6_23,c6_9),(c6_23,c6_10),(c6_23,c6_17),(c6_23,c6_31)] := complete_cert witness6_11_0 (by decide +kernel)
theorem segment6_11 : Complete 6 table6 seg6_11 := proven6_11_0
end Disk
