import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_23_0 : List (List Action) := [[.bad 261,.pressure 9216,.bad 1536,.bad 2560,.bad 2560,.bad 2560],[.bad 261,.pressure 12288,.bad 1536,.bad 1536,.bad 261,.bad 261],[.bad 2304,.bad 2304,.pressure 123145302325760,.bad 261,.bad 261,.bad 261],[.bad 2304,.bad 1792,.pressure 175921860462080,.bad 261,.bad 261,.bad 261]]
#time theorem proven6_23_0 : Complete 6 table6 [(c6_47,c6_2),(c6_47,c6_11),(c6_47,c6_29),(c6_47,c6_44)] := complete_cert witness6_23_0 (by decide +kernel)
theorem segment6_23 : Complete 6 table6 seg6_23 := proven6_23_0
end Disk
