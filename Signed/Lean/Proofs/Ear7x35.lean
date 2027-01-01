import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_35_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 8704,.bad 261,.bad 264,.bad 1792],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.pressure 11776,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 70368744190976,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 202310139531776,.bad 2304]]
#time theorem proven7_35_0 : Complete 7 table7 [(c7_70,c7_33),(c7_71,c7_24),(c7_71,c7_25),(c7_71,c7_105)] := complete_cert witness7_35_0 (by decide +kernel)
theorem segment7_35 : Complete 7 table7 seg7_35 := proven7_35_0
end Disk
