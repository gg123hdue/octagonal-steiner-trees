import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_142_0 : List (List Action) := [[.bad 261,.bad 1792,.bad 1792,.bad 1536,.pressure 70368744194048,.bad 261],[.bad 1536,.bad 1536,.bad 1536,.pressure 19456,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744198656,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 123145302334976,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 387028093016576,.bad 1792,.bad 1536]]
#time theorem proven7_142_0 : Complete 7 table7 [(c7_284,c7_25),(c7_285,c7_13),(c7_285,c7_14),(c7_285,c7_33),(c7_285,c7_98),(c7_285,c7_99),(c7_285,c7_235)] := complete_cert witness7_142_0 (by decide +kernel)
theorem segment7_142 : Complete 7 table7 seg7_142 := proven7_142_0
end Disk
