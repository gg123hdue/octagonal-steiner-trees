import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_7_0 : List (List Action) := [[.give 29 131072 3407899,.bad 2560,.bad 261,.bad 261,.bad 261,.bad 1792]]
#time theorem proven6_7_0 : Complete 6 table6 [(c6_14,c6_1)] := complete_cert witness6_7_0 (by decide +kernel)
theorem segment6_7 : Complete 6 table6 seg6_7 := proven6_7_0
end Disk
