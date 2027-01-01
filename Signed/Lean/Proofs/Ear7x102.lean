import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_102_0 : List (List Action) := [[.bad 261,.give 301 131080 131072,.bad 1536,.bad 1536,.bad 1536,.bad 261]]
#time theorem proven7_102_0 : Complete 7 table7 [(c7_205,c7_189)] := complete_cert witness7_102_0 (by decide +kernel)
theorem segment7_102 : Complete 7 table7 seg7_102 := proven7_102_0
end Disk
