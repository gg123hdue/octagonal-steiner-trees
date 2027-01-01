import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_111_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 246 131072 131072],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 268 131072 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 261,.give 282 917504 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 261,.give 296 917504 131072],[.bad 261,.bad 261,.pressure 22784,.bad 1536,.bad 2560,.bad 2560],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.pressure 20992,.bad 261]]
#time theorem proven7_111_0 : Complete 7 table7 [(c7_222,c7_1),(c7_222,c7_7),(c7_222,c7_20),(c7_222,c7_41),(c7_223,c7_2),(c7_223,c7_245)] := complete_cert witness7_111_0 (by decide +kernel)
theorem segment7_111 : Complete 7 table7 seg7_111 := proven7_111_0
end Disk
