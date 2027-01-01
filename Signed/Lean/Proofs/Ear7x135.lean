import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_135_0 : List (List Action) := [[.bad 261,.bad 1792,.bad 1792,.bad 1536,.pressure 70368744194048,.bad 261],[.bad 261,.bad 1792,.bad 1536,.bad 1536,.pressure 17920,.bad 261],[.bad 261,.bad 1792,.bad 1792,.bad 1536,.pressure 96757023262208,.bad 261],[.bad 261,.bad 1792,.bad 1792,.bad 1536,.pressure 123145302330368,.bad 261],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418609152,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_135_0 : Complete 7 table7 [(c7_270,c7_25),(c7_270,c7_45),(c7_270,c7_46),(c7_270,c7_47),(c7_271,c7_98),(c7_271,c7_99)] := complete_cert witness7_135_0 (by decide +kernel)
theorem segment7_135 : Complete 7 table7 seg7_135 := proven7_135_0
end Disk
