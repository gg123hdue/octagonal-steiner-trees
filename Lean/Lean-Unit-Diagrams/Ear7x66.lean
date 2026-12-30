import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_66_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 13312,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 24064,.bad 261,.bad 1792,.bad 1792]]
#time theorem proven7_66_0 : Complete 7 table7 [(c7_132,c7_14),(c7_132,c7_118)] := complete_cert witness7_66_0 (by decide +kernel)
theorem segment7_66 : Complete 7 table7 seg7_66 := proven7_66_0
end Disk
