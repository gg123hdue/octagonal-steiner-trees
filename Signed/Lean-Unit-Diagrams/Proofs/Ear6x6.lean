import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_6_0 : List (List Action) := [[.bad 2560,.bad 2560,.give 18 131080 131072,.bad 1792,.bad 1536,.bad 1536],[.give 28 131072 2621440,.bad 2560,.bad 261,.bad 261,.bad 264,.bad 1792],[.bad 1536,.pressure 5632,.bad 261,.bad 261,.bad 1792,.bad 1792],[.pressure 7464,.bad 2560,.bad 261,.bad 261,.bad 264,.bad 1792]]
#time theorem proven6_6_0 : Complete 6 table6 [(c6_12,c6_0),(c6_13,c6_1),(c6_13,c6_7),(c6_13,c6_9)] := complete_cert witness6_6_0 (by decide +kernel)
theorem segment6_6 : Complete 6 table6 seg6_6 := proven6_6_0
end Disk
