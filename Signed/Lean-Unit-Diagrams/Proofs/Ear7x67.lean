import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_67_0 : List (List Action) := [[.bad 1792,.bad 1536,.pressure 281474976731648,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976731648,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 175921860455936,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418592256,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418592256,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_67_0 : Complete 7 table7 [(c7_134,c7_142),(c7_134,c7_143),(c7_135,c7_63),(c7_135,c7_99),(c7_135,c7_102),(c7_135,c7_141),(c7_135,c7_142),(c7_135,c7_143)] := complete_cert witness7_67_0 (by decide +kernel)
def witness7_67_8 : List (List Action) := [[.bad 1792,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_67_8 : Complete 7 table7 [(c7_135,c7_146)] := complete_cert witness7_67_8 (by decide +kernel)
theorem segment7_67 : Complete 7 table7 seg7_67 := (complete_union proven7_67_0 proven7_67_8)
end Disk
