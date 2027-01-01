import Rows4
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness4_4_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 0,.bad 261,.bad 2304,.bad 1792],[.bad 1792,.bad 1792,.bad 1792,.bad 1536,.pressure 5632,.bad 2304]]
#time theorem proven4_4_0 : Complete 4 table4 [(c4_8,c4_10),(c4_9,c4_14)] := complete_cert witness4_4_0 (by decide +kernel)
theorem segment4_4 : Complete 4 table4 seg4_4 := proven4_4_0
end Disk
