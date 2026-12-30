import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_86_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 8704,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744189440,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 123145302325760,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 25600,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 27136,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 360639813939200,.bad 1792,.bad 1536]]
#time theorem proven7_86_0 : Complete 7 table7 [(c7_172,c7_4),(c7_172,c7_14),(c7_172,c7_33),(c7_172,c7_98),(c7_172,c7_99),(c7_172,c7_157),(c7_172,c7_198),(c7_172,c7_204)] := complete_cert witness7_86_0 (by decide +kernel)
def witness7_86_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 387028093007360,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 5632,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744186368,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 123145302322688,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 22528,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 24064,.bad 1792,.bad 1536]]
#time theorem proven7_86_8 : Complete 7 table7 [(c7_172,c7_235),(c7_173,c7_4),(c7_173,c7_14),(c7_173,c7_33),(c7_173,c7_98),(c7_173,c7_99),(c7_173,c7_157),(c7_173,c7_198)] := complete_cert witness7_86_8 (by decide +kernel)
def witness7_86_16 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 387028093004288,.bad 1792,.bad 1536]]
#time theorem proven7_86_16 : Complete 7 table7 [(c7_173,c7_235)] := complete_cert witness7_86_16 (by decide +kernel)
theorem segment7_86 : Complete 7 table7 seg7_86 := (complete_union proven7_86_0 (complete_union proven7_86_8 proven7_86_16))
end Disk
