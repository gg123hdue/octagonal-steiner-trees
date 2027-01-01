import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_103_0 : List (List Action) := [[.pressure 33280,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_103_0 : Complete 7 table7 [(c7_207,c7_181)] := complete_cert witness7_103_0 (by decide +kernel)
theorem segment7_103 : Complete 7 table7 seg7_103 := proven7_103_0
end Disk
