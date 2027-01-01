import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_115_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 123145302331904,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 175921860469760,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 11776,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744192512,.bad 1792,.bad 1536]]
#time theorem proven7_115_0 : Complete 7 table7 [(c7_230,c7_33),(c7_230,c7_61),(c7_230,c7_97),(c7_230,c7_98),(c7_230,c7_99),(c7_230,c7_102),(c7_231,c7_4),(c7_231,c7_14)] := complete_cert witness7_115_0 (by decide +kernel)
def witness7_115_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 123145302328832,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 123145302330368,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 264,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 264,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 264,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 24064,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 255086697669632,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 281474976737792,.bad 1792,.bad 1536]]
#time theorem proven7_115_8 : Complete 7 table7 [(c7_231,c7_33),(c7_231,c7_35),(c7_231,c7_60),(c7_231,c7_61),(c7_231,c7_63),(c7_231,c7_112),(c7_231,c7_117),(c7_231,c7_158)] := complete_cert witness7_115_8 (by decide +kernel)
def witness7_115_16 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 307863255805952,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 466192930214912,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 518969488351232,.bad 1792,.bad 1536]]
#time theorem proven7_115_16 : Complete 7 table7 [(c7_231,c7_162),(c7_231,c7_270),(c7_231,c7_284)] := complete_cert witness7_115_16 (by decide +kernel)
theorem segment7_115 : Complete 7 table7 seg7_115 := (complete_union proven7_115_0 (complete_union proven7_115_8 proven7_115_16))
end Disk
