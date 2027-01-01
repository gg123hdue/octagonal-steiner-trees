import Rows0
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness0_2_0 : List (List Action) := [[.bad 1280,.bad 1280,.bad 1280,.bad 260,.bad 260,.give 7 131072 131072]]
#time theorem proven0_2_0 : Complete 0 table0 [(c0_4,c0_6)] := complete_cert witness0_2_0 (by decide +kernel)
theorem segment0_2 : Complete 0 table0 seg0_2 := proven0_2_0
end Disk
