import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_147_0 : List (List Action) := [[.pressure 33280,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 36352,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 39424,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 33280,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 36352,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_147_0 : Complete 7 table7 [(c7_294,c7_181),(c7_294,c7_222),(c7_294,c7_248),(c7_295,c7_181),(c7_295,c7_222),(c7_295,c7_248)] := complete_cert witness7_147_0 (by decide +kernel)
theorem segment7_147 : Complete 7 table7 seg7_147 := proven7_147_0
end Disk
