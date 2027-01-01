import Rows0
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness0_0_0 : List (List Action) := [[.bad 1280,.bad 260,.give 6 131072 131072,.bad 1280,.bad 1280,.bad 1280],[.bad 1280,.bad 2304,.bad 1024,.bad 1792,.bad 260,.give 3 131072 131072]]
#time theorem proven0_0_0 : Complete 0 table0 [(c0_0,c0_5),(c0_1,c0_2)] := complete_cert witness0_0_0 (by decide +kernel)
theorem segment0_0 : Complete 0 table0 seg0_0 := proven0_0_0
end Disk
