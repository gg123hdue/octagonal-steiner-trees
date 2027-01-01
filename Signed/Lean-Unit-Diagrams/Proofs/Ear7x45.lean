import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_45_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 7168,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 175921860455936,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 175921860455936,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418592256,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418592256,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418592256,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_45_0 : Complete 7 table7 [(c7_90,c7_33),(c7_90,c7_61),(c7_90,c7_63),(c7_90,c7_98),(c7_90,c7_99),(c7_90,c7_102),(c7_90,c7_141),(c7_90,c7_142)] := complete_cert witness7_45_0 (by decide +kernel)
def witness7_45_8 : List (List Action) := [[.bad 1792,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 124 131080 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 150 131080 131072,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 169 917504 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 190 131080 131093,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 212 917504 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 289,.bad 1536]]
#time theorem proven7_45_8 : Complete 7 table7 [(c7_90,c7_143),(c7_90,c7_146),(c7_91,c7_1),(c7_91,c7_4),(c7_91,c7_7),(c7_91,c7_14),(c7_91,c7_20),(c7_91,c7_33)] := complete_cert witness7_45_8 (by decide +kernel)
def witness7_45_16 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 243 917504 131072],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 265 917504 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 278 131080 7864322,.give 279 917504 131074],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 18507,.bad 1538],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 773,.give 292 917504 131074],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 293 131080 393291,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 22097,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 850,.bad 1536]]
#time theorem proven7_45_16 : Complete 7 table7 [(c7_91,c7_41),(c7_91,c7_72),(c7_91,c7_113),(c7_91,c7_156),(c7_91,c7_157),(c7_91,c7_161),(c7_91,c7_200),(c7_91,c7_205)] := complete_cert witness7_45_16 (by decide +kernel)
def witness7_45_24 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 909,.bad 1538]]
#time theorem proven7_45_24 : Complete 7 table7 [(c7_91,c7_298)] := complete_cert witness7_45_24 (by decide +kernel)
theorem segment7_45 : Complete 7 table7 seg7_45 := (complete_union (complete_union proven7_45_0 proven7_45_8) (complete_union proven7_45_16 proven7_45_24))
end Disk
