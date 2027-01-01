import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_26_0 : List (List Action) := [[.bad 1792,.bad 1536,.pressure 228698418595328,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418595328,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976731648,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976731648,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976731648,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 7168,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 123145302319616,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 175921860455936,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_26_0 : Complete 7 table7 [(c7_52,c7_97),(c7_52,c7_98),(c7_52,c7_141),(c7_52,c7_142),(c7_52,c7_143),(c7_53,c7_33),(c7_53,c7_35),(c7_53,c7_60)] := complete_cert witness7_26_0 (by decide +kernel)
def witness7_26_8 : List (List Action) := [[.bad 1792,.bad 1536,.pressure 175921860455936,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 175921860455936,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418592256,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418592256,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418592256,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418592256,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976728576,.bad 773,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976728576,.bad 773,.bad 264,.bad 1792]]
#time theorem proven7_26_8 : Complete 7 table7 [(c7_53,c7_61),(c7_53,c7_63),(c7_53,c7_97),(c7_53,c7_98),(c7_53,c7_99),(c7_53,c7_102),(c7_53,c7_141),(c7_53,c7_142)] := complete_cert witness7_26_8 (by decide +kernel)
def witness7_26_16 : List (List Action) := [[.bad 1792,.bad 1536,.pressure 281474976728576,.bad 773,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976728576,.bad 773,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 20992,.bad 1794,.bad 1792]]
#time theorem proven7_26_16 : Complete 7 table7 [(c7_53,c7_143),(c7_53,c7_146),(c7_53,c7_205)] := complete_cert witness7_26_16 (by decide +kernel)
theorem segment7_26 : Complete 7 table7 seg7_26 := (complete_union proven7_26_0 (complete_union proven7_26_8 proven7_26_16))
end Disk
