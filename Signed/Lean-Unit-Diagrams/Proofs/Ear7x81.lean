import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_81_0 : List (List Action) := [[.bad 2560,.give 221 131080 131072,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 261,.give 287 131080 131072,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.give 299 131080 131072,.bad 1536,.bad 1536,.bad 1536,.bad 261]]
#time theorem proven7_81_0 : Complete 7 table7 [(c7_162,c7_9),(c7_162,c7_103),(c7_162,c7_148)] := complete_cert witness7_81_0 (by decide +kernel)
theorem segment7_81 : Complete 7 table7 seg7_81 := proven7_81_0
end Disk
