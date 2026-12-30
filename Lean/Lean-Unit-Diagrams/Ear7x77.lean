import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_77_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 8704,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744189440,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 123145302327296,.bad 264,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302327296,.bad 264,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 17920,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 202310139530240,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 228698418598400,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 255086697666560,.bad 1792,.bad 1536]]
#time theorem proven7_77_0 : Complete 7 table7 [(c7_154,c7_4),(c7_154,c7_14),(c7_154,c7_34),(c7_154,c7_35),(c7_154,c7_71),(c7_154,c7_75),(c7_154,c7_114),(c7_154,c7_118)] := complete_cert witness7_77_0 (by decide +kernel)
def witness7_77_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 360639813939200,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 387028093008896,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 413416372075520,.bad 1792,.bad 1536]]
#time theorem proven7_77_8 : Complete 7 table7 [(c7_154,c7_224),(c7_154,c7_225),(c7_154,c7_250)] := complete_cert witness7_77_8 (by decide +kernel)
theorem segment7_77 : Complete 7 table7 seg7_77 := (complete_union proven7_77_0 proven7_77_8)
end Disk
