import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_149_0 : List (List Action) := [[.bad 261,.bad 1792,.bad 1792,.bad 1536,.pressure 96757023265280,.bad 261],[.bad 261,.bad 1792,.bad 1792,.bad 1536,.pressure 123145302333440,.bad 261]]
#time theorem proven7_149_0 : Complete 7 table7 [(c7_298,c7_46),(c7_298,c7_47)] := complete_cert witness7_149_0 (by decide +kernel)
theorem segment7_149 : Complete 7 table7 seg7_149 := proven7_149_0
end Disk
