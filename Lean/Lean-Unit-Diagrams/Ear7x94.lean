import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_94_0 : List (List Action) := [[.pressure 96757023257600,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 228698418598400,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 228698418598400,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 360639813939200,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.bad 2560,.bad 2560,.bad 261,.bad 264,.give 205 131072 131072,.bad 1280],[.pressure 39424,.bad 261,.bad 2304,.bad 1792,.bad 1792,.bad 1538]]
#time theorem proven7_94_0 : Complete 7 table7 [(c7_188,c7_40),(c7_188,c7_132),(c7_188,c7_136),(c7_188,c7_233),(c7_189,c7_0),(c7_189,c7_301)] := complete_cert witness7_94_0 (by decide +kernel)
theorem segment7_94 : Complete 7 table7 seg7_94 := proven7_94_0
end Disk
