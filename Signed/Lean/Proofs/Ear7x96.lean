import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_96_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 123145302327552,.bad 261,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302327552,.bad 261,.bad 1792,.bad 1792]]
#time theorem proven7_96_0 : Complete 7 table7 [(c7_193,c7_34),(c7_193,c7_35)] := complete_cert witness7_96_0 (by decide +kernel)
theorem segment7_96 : Complete 7 table7 seg7_96 := proven7_96_0
end Disk
