import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_17_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 264,.pressure 9728,.bad 1536,.bad 1536],[.bad 1536,.pressure 123145302321152,.bad 261,.bad 264,.bad 1792,.bad 1792],[.bad 1792,.pressure 175921860457472,.bad 261,.bad 261,.bad 1792,.bad 1792]]
#time theorem proven6_17_0 : Complete 6 table6 [(c6_34,c6_0),(c6_35,c6_32),(c6_35,c6_42)] := complete_cert witness6_17_0 (by decide +kernel)
theorem segment6_17 : Complete 6 table6 seg6_17 := proven6_17_0
end Disk
