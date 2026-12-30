import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_132_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 261,.bad 264,.pressure 28271,.bad 1536],[.pressure 33280,.bad 2309,.bad 2304,.bad 1792,.bad 1792,.bad 1792],[.pressure 28672,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 31744,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 31744,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 33280,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 34816,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_132_0 : Complete 7 table7 [(c7_264,c7_0),(c7_264,c7_299),(c7_265,c7_179),(c7_265,c7_181),(c7_265,c7_219),(c7_265,c7_220),(c7_265,c7_222),(c7_265,c7_247)] := complete_cert witness7_132_0 (by decide +kernel)
def witness7_132_8 : List (List Action) := [[.pressure 36352,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_132_8 : Complete 7 table7 [(c7_265,c7_248)] := complete_cert witness7_132_8 (by decide +kernel)
theorem segment7_132 : Complete 7 table7 seg7_132 := (complete_union proven7_132_0 proven7_132_8)
end Disk
