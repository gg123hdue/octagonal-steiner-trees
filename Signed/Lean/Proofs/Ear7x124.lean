import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_124_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 269 131072 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 261,.give 283 131072 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 261,.give 297 917504 131072]]
#time theorem proven7_124_0 : Complete 7 table7 [(c7_248,c7_1),(c7_248,c7_7),(c7_248,c7_20)] := complete_cert witness7_124_0 (by decide +kernel)
theorem segment7_124 : Complete 7 table7 seg7_124 := proven7_124_0
end Disk
