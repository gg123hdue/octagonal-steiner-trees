import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_75_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 261,.bad 264,.pressure 17477,.bad 1536],[.pressure 11776,.bad 261,.bad 264,.bad 1792,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 492581209287680,.bad 773,.bad 1792,.bad 1792]]
#time theorem proven7_75_0 : Complete 7 table7 [(c7_150,c7_0),(c7_150,c7_111),(c7_151,c7_275)] := complete_cert witness7_75_0 (by decide +kernel)
theorem segment7_75 : Complete 7 table7 seg7_75 := proven7_75_0
end Disk
