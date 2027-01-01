import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_88_0 : List (List Action) := [[.bad 1792,.pressure 228698418609152,.bad 2560,.bad 261,.bad 261,.bad 1792],[.bad 1792,.pressure 228698418609152,.bad 2560,.bad 261,.bad 261,.bad 1792],[.bad 1536,.bad 1536,.pressure 17920,.bad 261,.bad 1792,.bad 1792]]
#time theorem proven7_88_0 : Complete 7 table7 [(c7_176,c7_98),(c7_176,c7_99),(c7_177,c7_31)] := complete_cert witness7_88_0 (by decide +kernel)
theorem segment7_88 : Complete 7 table7 seg7_88 := proven7_88_0
end Disk
