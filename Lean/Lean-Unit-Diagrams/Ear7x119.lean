import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_119_0 : List (List Action) := [[.bad 261,.bad 261,.pressure 24320,.bad 1536,.bad 2560,.bad 2560],[.bad 261,.bad 261,.pressure 36608,.bad 1536,.bad 261,.bad 261],[.pressure 39424,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_119_0 : Complete 7 table7 [(c7_238,c7_2),(c7_238,c7_103),(c7_239,c7_222)] := complete_cert witness7_119_0 (by decide +kernel)
theorem segment7_119 : Complete 7 table7 seg7_119 := proven7_119_0
end Disk
