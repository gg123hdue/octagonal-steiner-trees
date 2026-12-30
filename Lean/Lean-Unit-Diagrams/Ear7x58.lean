import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_58_0 : List (List Action) := [[.bad 261,.bad 261,.pressure 7424,.bad 1536,.bad 2560,.bad 2560],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.pressure 7168,.bad 261],[.bad 261,.give 286 131080 131074,.bad 1536,.bad 1536,.bad 1536,.bad 261]]
#time theorem proven7_58_0 : Complete 7 table7 [(c7_116,c7_2),(c7_116,c7_47),(c7_117,c7_148)] := complete_cert witness7_58_0 (by decide +kernel)
theorem segment7_58 : Complete 7 table7 seg7_58 := proven7_58_0
end Disk
