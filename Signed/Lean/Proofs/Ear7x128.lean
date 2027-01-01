import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_128_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 17920,.bad 261,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 13312,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 24064,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_128_0 : Complete 7 table7 [(c7_256,c7_31),(c7_257,c7_14),(c7_257,c7_118)] := complete_cert witness7_128_0 (by decide +kernel)
theorem segment7_128 : Complete 7 table7 seg7_128 := proven7_128_0
end Disk
