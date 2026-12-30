import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_126_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 261,.bad 264,.pressure 26624,.bad 1536],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_126_0 : Complete 7 table7 [(c7_252,c7_0),(c7_253,c7_98),(c7_253,c7_99)] := complete_cert witness7_126_0 (by decide +kernel)
theorem segment7_126 : Complete 7 table7 seg7_126 := proven7_126_0
end Disk
