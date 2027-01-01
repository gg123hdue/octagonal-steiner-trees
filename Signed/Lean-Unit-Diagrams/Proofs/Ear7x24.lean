import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_24_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 5632,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744186368,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 123145302327296,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302327296,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 13312,.bad 264,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 14848,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 202310139527168,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 228698418595328,.bad 1792,.bad 1536]]
#time theorem proven7_24_0 : Complete 7 table7 [(c7_49,c7_4),(c7_49,c7_14),(c7_49,c7_34),(c7_49,c7_35),(c7_49,c7_41),(c7_49,c7_71),(c7_49,c7_75),(c7_49,c7_114)] := complete_cert witness7_24_0 (by decide +kernel)
def witness7_24_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 255086697663488,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 360639813936128,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 413416372072448,.bad 1792,.bad 1536]]
#time theorem proven7_24_8 : Complete 7 table7 [(c7_49,c7_118),(c7_49,c7_224),(c7_49,c7_250)] := complete_cert witness7_24_8 (by decide +kernel)
theorem segment7_24 : Complete 7 table7 seg7_24 := (complete_union proven7_24_0 proven7_24_8)
end Disk
