import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_79_0 : List (List Action) := [[.bad 261,.bad 1792,.bad 1792,.bad 1536,.pressure 70368744194048,.bad 261]]
#time theorem proven7_79_0 : Complete 7 table7 [(c7_158,c7_25)] := complete_cert witness7_79_0 (by decide +kernel)
theorem segment7_79 : Complete 7 table7 seg7_79 := proven7_79_0
end Disk
