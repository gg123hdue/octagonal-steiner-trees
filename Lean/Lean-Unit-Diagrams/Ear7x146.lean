import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_146_0 : List (List Action) := [[.pressure 39424,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 42496,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.bad 2560,.bad 2560,.bad 261,.bad 264,.pressure 34304,.bad 1536],[.pressure 39424,.bad 261,.bad 2304,.bad 1792,.bad 1792,.bad 1538]]
#time theorem proven7_146_0 : Complete 7 table7 [(c7_292,c7_222),(c7_292,c7_248),(c7_293,c7_0),(c7_293,c7_301)] := complete_cert witness7_146_0 (by decide +kernel)
theorem segment7_146 : Complete 7 table7 seg7_146 := proven7_146_0
end Disk
