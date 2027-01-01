import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_98_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 175921860469760,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860469760,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860469760,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744192512,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 123145302328832,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 123145302330368,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_98_0 : Complete 7 table7 [(c7_196,c7_60),(c7_196,c7_61),(c7_196,c7_63),(c7_197,c7_14),(c7_197,c7_33),(c7_197,c7_35),(c7_197,c7_60),(c7_197,c7_61)] := complete_cert witness7_98_0 (by decide +kernel)
def witness7_98_8 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 24064,.bad 264,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 255086697669632,.bad 264,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 307863255805952,.bad 1792,.bad 1536]]
#time theorem proven7_98_8 : Complete 7 table7 [(c7_197,c7_63),(c7_197,c7_112),(c7_197,c7_117),(c7_197,c7_162)] := complete_cert witness7_98_8 (by decide +kernel)
theorem segment7_98 : Complete 7 table7 seg7_98 := (complete_union proven7_98_0 proven7_98_8)
end Disk
