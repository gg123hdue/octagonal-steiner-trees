import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_137_0 : List (List Action) := [[.bad 261,.bad 261,.pressure 30464,.bad 1536,.bad 2560,.bad 2560]]
#time theorem proven7_137_0 : Complete 7 table7 [(c7_275,c7_2)] := complete_cert witness7_137_0 (by decide +kernel)
theorem segment7_137 : Complete 7 table7 seg7_137 := proven7_137_0
end Disk
