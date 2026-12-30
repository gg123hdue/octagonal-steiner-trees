import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_5_0 : List (List Action) := [[.bad 261,.give 15 131072 2621440,.bad 1280,.bad 1280,.bad 1280,.bad 261],[.bad 261,.give 35 131072 4194306,.bad 1536,.bad 261,.bad 261,.bad 261],[.bad 2304,.bad 2304,.pressure 123145302321152,.bad 261,.bad 261,.bad 261],[.bad 2304,.bad 2304,.pressure 123145302321152,.bad 261,.bad 261,.bad 2304],[.bad 2304,.bad 2304,.pressure 175921860457472,.bad 261,.bad 261,.bad 261],[.bad 2304,.bad 1792,.bad 1536,.pressure 10240,.bad 261,.bad 2304],[.bad 2560,.bad 261,.bad 264,.give 17 131072 2621440,.bad 1280,.bad 2560],[.bad 261,.bad 261,.bad 2304,.give 41 917506 4194304,.bad 1536,.bad 1536]]
#time theorem proven6_5_0 : Complete 6 table6 [(c6_10,c6_2),(c6_10,c6_11),(c6_10,c6_29),(c6_10,c6_34),(c6_10,c6_44),(c6_10,c6_45),(c6_11,c6_0),(c6_11,c6_13)] := complete_cert witness6_5_0 (by decide +kernel)
theorem segment6_5 : Complete 6 table6 seg6_5 := proven6_5_0
end Disk
