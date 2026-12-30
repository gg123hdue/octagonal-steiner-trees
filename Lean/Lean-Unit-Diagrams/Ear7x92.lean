import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_92_0 : List (List Action) := [[.bad 2560,.pressure 22016,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 2560,.pressure 25088,.bad 1536,.bad 1536,.bad 1536,.bad 2560]]
#time theorem proven7_92_0 : Complete 7 table7 [(c7_184,c7_9),(c7_184,c7_23)] := complete_cert witness7_92_0 (by decide +kernel)
theorem segment7_92 : Complete 7 table7 seg7_92 := proven7_92_0
end Disk
