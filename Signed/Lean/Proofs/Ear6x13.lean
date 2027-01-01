import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_13_0 : List (List Action) := [[.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536,.pressure 70368744186368],[.bad 261,.bad 264,.bad 1792,.bad 1792,.bad 1792,.pressure 4096]]
#time theorem proven6_13_0 : Complete 6 table6 [(c6_26,c6_8),(c6_27,c6_8)] := complete_cert witness6_13_0 (by decide +kernel)
theorem segment6_13 : Complete 6 table6 seg6_13 := proven6_13_0
end Disk
