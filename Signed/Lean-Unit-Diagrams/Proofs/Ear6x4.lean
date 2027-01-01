import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_4_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.give 21 131080 131072,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2564,.give 27 917504 131072,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.give 43 917506 131074,.bad 1536],[.bad 1792,.bad 1792,.bad 1536,.bad 1536,.pressure 7168,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.pressure 123145302321152,.bad 261,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.pressure 123145302321152,.bad 261,.bad 2304],[.bad 1792,.bad 1536,.bad 1536,.bad 1536,.pressure 0,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.pressure 149533581389312,.bad 261,.bad 2304]]
#time theorem proven6_4_0 : Complete 6 table6 [(c6_8,c6_1),(c6_8,c6_3),(c6_8,c6_16),(c6_9,c6_28),(c6_9,c6_29),(c6_9,c6_34),(c6_9,c6_36),(c6_9,c6_39)] := complete_cert witness6_4_0 (by decide +kernel)
def witness6_4_8 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.pressure 175921860457472,.bad 261,.bad 2304],[.bad 1792,.bad 1792,.bad 1536,.pressure 255086697661952,.bad 2306,.bad 2304]]
#time theorem proven6_4_8 : Complete 6 table6 [(c6_9,c6_44),(c6_9,c6_48)] := complete_cert witness6_4_8 (by decide +kernel)
theorem segment6_4 : Complete 6 table6 seg6_4 := (complete_union proven6_4_0 proven6_4_8)
end Disk
