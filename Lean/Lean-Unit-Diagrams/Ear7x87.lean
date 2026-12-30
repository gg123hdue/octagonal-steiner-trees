import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_87_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 2560,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744183296,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 19456,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 20992,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 387028093001216,.bad 1792,.bad 1536]]
#time theorem proven7_87_0 : Complete 7 table7 [(c7_174,c7_4),(c7_174,c7_14),(c7_174,c7_98),(c7_174,c7_99),(c7_174,c7_157),(c7_174,c7_198),(c7_174,c7_235)] := complete_cert witness7_87_0 (by decide +kernel)
theorem segment7_87 : Complete 7 table7 seg7_87 := proven7_87_0
end Disk
