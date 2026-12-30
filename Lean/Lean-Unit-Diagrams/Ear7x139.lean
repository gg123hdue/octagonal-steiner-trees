import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_139_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 261,.bad 264,.pressure 31232,.bad 1536],[.pressure 202310139536384,.bad 261,.bad 264,.bad 1792,.bad 1792,.bad 1792],[.pressure 33280,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 34816,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 36352,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 37888,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 39424,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_139_0 : Complete 7 table7 [(c7_278,c7_0),(c7_278,c7_111),(c7_279,c7_181),(c7_279,c7_220),(c7_279,c7_222),(c7_279,c7_247),(c7_279,c7_248)] := complete_cert witness7_139_0 (by decide +kernel)
theorem segment7_139 : Complete 7 table7 seg7_139 := proven7_139_0
end Disk
