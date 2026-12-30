import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_19_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 264,.pressure 10752,.bad 1536,.bad 1536]]
#time theorem proven6_19_0 : Complete 6 table6 [(c6_39,c6_0)] := complete_cert witness6_19_0 (by decide +kernel)
theorem segment6_19 : Complete 6 table6 seg6_19 := proven6_19_0
end Disk
