import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_148_0 : List (List Action) := [[.pressure 27136,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 33280,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 24064,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 27136,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_148_0 : Complete 7 table7 [(c7_296,c7_181),(c7_296,c7_222),(c7_296,c7_248),(c7_297,c7_181),(c7_297,c7_222),(c7_297,c7_248)] := complete_cert witness7_148_0 (by decide +kernel)
theorem segment7_148 : Complete 7 table7 seg7_148 := proven7_148_0
end Disk
