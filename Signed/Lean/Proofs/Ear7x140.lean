import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_140_0 : List (List Action) := [[.pressure 28672,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 31744,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 33280,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 34816,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 36352,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 25600,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 27136,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_140_0 : Complete 7 table7 [(c7_280,c7_179),(c7_280,c7_181),(c7_280,c7_220),(c7_280,c7_222),(c7_280,c7_247),(c7_280,c7_248),(c7_281,c7_179),(c7_281,c7_181)] := complete_cert witness7_140_0 (by decide +kernel)
def witness7_140_8 : List (List Action) := [[.pressure 28672,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 31744,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 33280,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_140_8 : Complete 7 table7 [(c7_281,c7_220),(c7_281,c7_222),(c7_281,c7_247),(c7_281,c7_248)] := complete_cert witness7_140_8 (by decide +kernel)
theorem segment7_140 : Complete 7 table7 seg7_140 := (complete_union proven7_140_0 proven7_140_8)
end Disk
