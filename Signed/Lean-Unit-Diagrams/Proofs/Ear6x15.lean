import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_15_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.give 39 131072 131072,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.pressure 13843,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 261,.give 49 131072 393216,.bad 1536],[.bad 261,.pressure 9216,.bad 1280,.bad 1280,.bad 1280,.bad 2560],[.bad 261,.pressure 12288,.bad 1536,.bad 261,.bad 261,.bad 261],[.bad 2304,.bad 2304,.pressure 123145302325760,.bad 261,.bad 261,.bad 261],[.bad 2304,.bad 2304,.pressure 123145302325760,.bad 261,.bad 261,.bad 2306],[.bad 2304,.bad 2304,.pressure 16384,.bad 261,.bad 261,.bad 2304]]
#time theorem proven6_15_0 : Complete 6 table6 [(c6_30,c6_1),(c6_30,c6_9),(c6_30,c6_31),(c6_31,c6_2),(c6_31,c6_11),(c6_31,c6_29),(c6_31,c6_34),(c6_31,c6_39)] := complete_cert witness6_15_0 (by decide +kernel)
def witness6_15_8 : List (List Action) := [[.bad 2304,.bad 2304,.pressure 175921860462080,.bad 261,.bad 261,.bad 261]]
#time theorem proven6_15_8 : Complete 6 table6 [(c6_31,c6_44)] := complete_cert witness6_15_8 (by decide +kernel)
theorem segment6_15 : Complete 6 table6 seg6_15 := (complete_union proven6_15_0 proven6_15_8)
end Disk
