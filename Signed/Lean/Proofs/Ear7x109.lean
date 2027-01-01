import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_109_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 16384,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 19456,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 334251534867968,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_109_0 : Complete 7 table7 [(c7_218,c7_14),(c7_218,c7_33),(c7_219,c7_184)] := complete_cert witness7_109_0 (by decide +kernel)
theorem segment7_109 : Complete 7 table7 seg7_109 := proven7_109_0
end Disk
