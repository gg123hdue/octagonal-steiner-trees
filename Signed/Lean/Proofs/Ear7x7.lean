import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_7_0 : List (List Action) := [[.bad 261,.give 40 131080 131072,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.give 69 917512 131074,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.give 110 917512 131074,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.give 132 131080 393216,.bad 1538,.bad 1536,.bad 1538,.bad 261],[.bad 261,.give 177 917512 393218,.bad 1538,.bad 1536,.bad 1538,.bad 261],[.bad 261,.give 217 393224 393218,.bad 1538,.bad 1536,.bad 1538,.bad 261]]
#time theorem proven7_7_0 : Complete 7 table7 [(c7_14,c7_9),(c7_14,c7_23),(c7_14,c7_44),(c7_14,c7_64),(c7_14,c7_104),(c7_14,c7_148)] := complete_cert witness7_7_0 (by decide +kernel)
theorem segment7_7 : Complete 7 table7 seg7_7 := proven7_7_0
end Disk
