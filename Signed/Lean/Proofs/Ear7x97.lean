import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_97_0 : List (List Action) := [[.bad 1792,.bad 1536,.pressure 175921860472832,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 175921860469760,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418606080,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418606080,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_97_0 : Complete 7 table7 [(c7_194,c7_61),(c7_194,c7_97),(c7_194,c7_98),(c7_194,c7_99),(c7_194,c7_102),(c7_195,c7_61),(c7_195,c7_97),(c7_195,c7_98)] := complete_cert witness7_97_0 (by decide +kernel)
def witness7_97_8 : List (List Action) := [[.bad 1792,.bad 1536,.pressure 228698418606080,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418606080,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_97_8 : Complete 7 table7 [(c7_195,c7_99),(c7_195,c7_102)] := complete_cert witness7_97_8 (by decide +kernel)
theorem segment7_97 : Complete 7 table7 seg7_97 := (complete_union proven7_97_0 proven7_97_8)
end Disk
