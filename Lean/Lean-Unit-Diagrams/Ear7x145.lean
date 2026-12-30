import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_145_0 : List (List Action) := [[.pressure 45568,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_145_0 : Complete 7 table7 [(c7_291,c7_248)] := complete_cert witness7_145_0 (by decide +kernel)
theorem segment7_145 : Complete 7 table7 seg7_145 := proven7_145_0
end Disk
