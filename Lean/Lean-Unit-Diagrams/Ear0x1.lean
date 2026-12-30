import Rows0
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness0_1_0 : List (List Action) := [[.bad 260,.give 4 131072 131072,.bad 1280,.bad 1024,.bad 1024,.bad 260],[.give 5 131072 131072,.bad 1280,.bad 1280,.bad 1280,.bad 260,.bad 1280]]
#time theorem proven0_1_0 : Complete 0 table0 [(c0_2,c0_0),(c0_2,c0_3)] := complete_cert witness0_1_0 (by decide +kernel)
theorem segment0_1 : Complete 0 table0 seg0_1 := proven0_1_0
end Disk
