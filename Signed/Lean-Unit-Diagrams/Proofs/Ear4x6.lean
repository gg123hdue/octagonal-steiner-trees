import Rows4
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness4_6_0 : List (List Action) := [[.bad 1792,.bad 1792,.bad 1792,.bad 1536,.pressure 2560,.bad 264]]
#time theorem proven4_6_0 : Complete 4 table4 [(c4_13,c4_5)] := complete_cert witness4_6_0 (by decide +kernel)
theorem segment4_6 : Complete 4 table4 seg4_6 := proven4_6_0
end Disk
