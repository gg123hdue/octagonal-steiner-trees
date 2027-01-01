import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_108_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 2560,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744183296,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 123145302319616,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 228698418612224,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 19456,.bad 1792,.bad 1536]]
#time theorem proven7_108_0 : Complete 7 table7 [(c7_216,c7_4),(c7_216,c7_14),(c7_216,c7_33),(c7_216,c7_98),(c7_216,c7_157)] := complete_cert witness7_108_0 (by decide +kernel)
theorem segment7_108 : Complete 7 table7 seg7_108 := proven7_108_0
end Disk
