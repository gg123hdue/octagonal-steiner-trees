import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_131_0 : List (List Action) := [[.pressure 39424,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 42496,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 33280,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 34816,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 36352,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 37888,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 39424,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_131_0 : Complete 7 table7 [(c7_262,c7_222),(c7_262,c7_248),(c7_263,c7_181),(c7_263,c7_220),(c7_263,c7_222),(c7_263,c7_247),(c7_263,c7_248)] := complete_cert witness7_131_0 (by decide +kernel)
theorem segment7_131 : Complete 7 table7 seg7_131 := proven7_131_0
end Disk
