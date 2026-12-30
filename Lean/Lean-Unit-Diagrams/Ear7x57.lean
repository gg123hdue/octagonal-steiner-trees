import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_57_0 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 202310139531776,.bad 2304]]
#time theorem proven7_57_0 : Complete 7 table7 [(c7_114,c7_105)] := complete_cert witness7_57_0 (by decide +kernel)
theorem segment7_57 : Complete 7 table7 seg7_57 := proven7_57_0
end Disk
