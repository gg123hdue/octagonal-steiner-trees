import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_80_0 : List (List Action) := [[.bad 261,.bad 261,.pressure 18432,.bad 1536,.bad 2560,.bad 2560],[.bad 261,.bad 261,.pressure 27648,.bad 1536,.bad 261,.bad 261]]
#time theorem proven7_80_0 : Complete 7 table7 [(c7_160,c7_2),(c7_160,c7_64)] := complete_cert witness7_80_0 (by decide +kernel)
theorem segment7_80 : Complete 7 table7 seg7_80 := proven7_80_0
end Disk
