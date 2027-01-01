import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_114_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744189440,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 123145302327552,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302327552,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 202310139530240,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 175921860472832,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_114_0 : Complete 7 table7 [(c7_228,c7_14),(c7_228,c7_34),(c7_228,c7_35),(c7_228,c7_75),(c7_229,c7_61),(c7_229,c7_97),(c7_229,c7_98),(c7_229,c7_99)] := complete_cert witness7_114_0 (by decide +kernel)
def witness7_114_8 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_114_8 : Complete 7 table7 [(c7_229,c7_102)] := complete_cert witness7_114_8 (by decide +kernel)
theorem segment7_114 : Complete 7 table7 seg7_114 := (complete_union proven7_114_0 proven7_114_8)
end Disk
