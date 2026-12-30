import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_44_0 : List (List Action) := [[.give 123 917504 7340032,.bad 1280,.bad 2560,.bad 2560,.bad 261,.bad 264],[.bad 1536,.bad 1536,.pressure 0,.bad 261,.bad 264,.bad 1792],[.bad 1792,.pressure 123145302330368,.bad 2560,.bad 261,.bad 261,.bad 264],[.bad 1792,.pressure 22528,.bad 2560,.bad 261,.bad 261,.bad 1792],[.bad 1792,.pressure 175921860466688,.bad 2560,.bad 261,.bad 261,.bad 1792],[.bad 1792,.pressure 175921860466688,.bad 2560,.bad 261,.bad 261,.bad 1792],[.bad 1536,.bad 1536,.pressure 0,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 14848,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_44_0 : Complete 7 table7 [(c7_88,c7_1),(c7_88,c7_8),(c7_88,c7_35),(c7_88,c7_60),(c7_88,c7_61),(c7_88,c7_63),(c7_88,c7_139),(c7_88,c7_144)] := complete_cert witness7_44_0 (by decide +kernel)
def witness7_44_8 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 27136,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 228698418595328,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976731648,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976731648,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 281474976731648,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_44_8 : Complete 7 table7 [(c7_88,c7_273),(c7_89,c7_98),(c7_89,c7_141),(c7_89,c7_142),(c7_89,c7_143)] := complete_cert witness7_44_8 (by decide +kernel)
theorem segment7_44 : Complete 7 table7 seg7_44 := (complete_union proven7_44_0 proven7_44_8)
end Disk
