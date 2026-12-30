import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_9_0 : List (List Action) := [[.bad 261,.pressure 6681,.bad 1536,.bad 1536,.bad 261,.bad 261],[.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1792,.pressure 43980465116672],[.pressure 7168,.bad 1792,.bad 1792,.bad 1792,.bad 1536,.bad 266]]
#time theorem proven6_9_0 : Complete 6 table6 [(c6_18,c6_2),(c6_19,c6_14),(c6_19,c6_23)] := complete_cert witness6_9_0 (by decide +kernel)
theorem segment6_9 : Complete 6 table6 seg6_9 := proven6_9_0
end Disk
