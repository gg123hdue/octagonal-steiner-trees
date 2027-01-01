import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_101_0 : List (List Action) := [[.bad 261,.bad 261,.pressure 21504,.bad 1536,.bad 2560,.bad 2560],[.bad 261,.bad 261,.pressure 30720,.bad 1536,.bad 261,.bad 261],[.bad 261,.bad 261,.pressure 10496,.bad 1536,.bad 2560,.bad 2560],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.pressure 10240,.bad 261]]
#time theorem proven7_101_0 : Complete 7 table7 [(c7_202,c7_2),(c7_202,c7_64),(c7_203,c7_2),(c7_203,c7_82)] := complete_cert witness7_101_0 (by decide +kernel)
theorem segment7_101 : Complete 7 table7 seg7_101 := proven7_101_0
end Disk
