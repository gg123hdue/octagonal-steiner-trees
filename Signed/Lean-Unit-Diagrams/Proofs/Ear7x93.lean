import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_93_0 : List (List Action) := [[.bad 2560,.pressure 22016,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 2560,.bad 2560,.bad 261,.bad 264,.give 204 131072 10485760,.bad 1280]]
#time theorem proven7_93_0 : Complete 7 table7 [(c7_186,c7_9),(c7_187,c7_0)] := complete_cert witness7_93_0 (by decide +kernel)
theorem segment7_93 : Complete 7 table7 seg7_93 := proven7_93_0
end Disk
