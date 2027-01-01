import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_14_0 : List (List Action) := [[.bad 2560,.bad 2560,.give 32 131080 131072,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.pressure 11277,.bad 1792,.bad 1536,.bad 1536,.bad 1536],[.bad 2560,.give 42 131080 393216,.bad 1792,.bad 1792,.bad 1536,.bad 1536],[.bad 2560,.give 47 131080 393244,.bad 1792,.bad 1792,.bad 1536,.bad 1536],[.bad 261,.pressure 811,.bad 1792,.bad 1536,.bad 1536,.bad 1536],[.bad 2560,.bad 2560,.pressure 7680,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.pressure 10240,.bad 1792,.bad 1536,.bad 1536,.bad 1536],[.bad 2560,.pressure 10752,.bad 1792,.bad 1536,.bad 1536,.bad 1536]]
#time theorem proven6_14_0 : Complete 6 table6 [(c6_28,c6_0),(c6_28,c6_5),(c6_28,c6_6),(c6_28,c6_23),(c6_28,c6_35),(c6_29,c6_0),(c6_29,c6_5),(c6_29,c6_6)] := complete_cert witness6_14_0 (by decide +kernel)
def witness6_14_8 : List (List Action) := [[.bad 2560,.pressure 15872,.bad 1792,.bad 1536,.bad 1536,.bad 1536]]
#time theorem proven6_14_8 : Complete 6 table6 [(c6_29,c6_23)] := complete_cert witness6_14_8 (by decide +kernel)
theorem segment6_14 : Complete 6 table6 seg6_14 := (complete_union proven6_14_0 proven6_14_8)
end Disk
