import Rows0
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness0_3_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.bad 1280,.give 8 131072 131072,.bad 2048]]
#time theorem proven0_3_0 : Complete 0 table0 [(c0_6,c0_7)] := complete_cert witness0_3_0 (by decide +kernel)
theorem segment0_3 : Complete 0 table0 seg0_3 := proven0_3_0
end Disk
