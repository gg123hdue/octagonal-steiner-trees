import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_64_0 : List (List Action) := [[.give 170 917504 8912896,.bad 1280,.bad 2560,.bad 2560,.bad 261,.bad 264],[.bad 1792,.pressure 175921860469760,.bad 2560,.bad 261,.bad 261,.bad 264],[.bad 1792,.pressure 28672,.bad 2560,.bad 261,.bad 261,.bad 1792],[.bad 1792,.pressure 228698418606080,.bad 2560,.bad 261,.bad 261,.bad 1792],[.bad 1792,.pressure 228698418606080,.bad 2560,.bad 261,.bad 261,.bad 1792],[.bad 1792,.pressure 228698418606080,.bad 2560,.bad 261,.bad 261,.bad 1792],[.bad 1536,.bad 1536,.pressure 0,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 33280,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_64_0 : Complete 7 table7 [(c7_129,c7_1),(c7_129,c7_61),(c7_129,c7_97),(c7_129,c7_98),(c7_129,c7_99),(c7_129,c7_102),(c7_129,c7_182),(c7_129,c7_300)] := complete_cert witness7_64_0 (by decide +kernel)
theorem segment7_64 : Complete 7 table7 seg7_64 := proven7_64_0
end Disk
