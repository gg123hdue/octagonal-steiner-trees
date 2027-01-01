import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_12_0 : List (List Action) := [[.bad 1792,.bad 1792,.bad 1536,.give 30 917504 2621468,.bad 261,.bad 261]]
#time theorem proven6_12_0 : Complete 6 table6 [(c6_24,c6_2)] := complete_cert witness6_12_0 (by decide +kernel)
theorem segment6_12 : Complete 6 table6 seg6_12 := proven6_12_0
end Disk
