import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_54_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 123145302330368,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302330368,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744189440,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 123145302327296,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302327296,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 202310139530240,.bad 264,.bad 1536],[.bad 1536,.bad 1536,.pressure 202310139531776,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 255086697666560,.bad 1792,.bad 1536]]
#time theorem proven7_54_0 : Complete 7 table7 [(c7_108,c7_34),(c7_108,c7_35),(c7_109,c7_14),(c7_109,c7_34),(c7_109,c7_35),(c7_109,c7_75),(c7_109,c7_76),(c7_109,c7_118)] := complete_cert witness7_54_0 (by decide +kernel)
def witness7_54_8 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 387028093008896,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_54_8 : Complete 7 table7 [(c7_109,c7_225)] := complete_cert witness7_54_8 (by decide +kernel)
theorem segment7_54 : Complete 7 table7 seg7_54 := (complete_union proven7_54_0 proven7_54_8)
end Disk
