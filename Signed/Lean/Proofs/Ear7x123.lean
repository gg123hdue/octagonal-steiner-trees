import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_123_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 334251534864896,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_123_0 : Complete 7 table7 [(c7_247,c7_184)] := complete_cert witness7_123_0 (by decide +kernel)
theorem segment7_123 : Complete 7 table7 seg7_123 := proven7_123_0
end Disk
