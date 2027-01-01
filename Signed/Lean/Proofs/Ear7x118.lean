import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_118_0 : List (List Action) := [[.bad 261,.bad 1792,.bad 1792,.bad 1536,.pressure 11776,.bad 261],[.bad 261,.bad 1792,.bad 1792,.bad 1536,.pressure 70368744190976,.bad 261]]
#time theorem proven7_118_0 : Complete 7 table7 [(c7_236,c7_24),(c7_236,c7_25)] := complete_cert witness7_118_0 (by decide +kernel)
theorem segment7_118 : Complete 7 table7 seg7_118 := proven7_118_0
end Disk
