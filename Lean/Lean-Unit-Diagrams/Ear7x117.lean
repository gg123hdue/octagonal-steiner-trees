import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_117_0 : List (List Action) := [[.bad 261,.bad 261,.give 248 917504 131072,.bad 1280,.bad 1280,.bad 2560],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.pressure 30208,.bad 261],[.bad 261,.bad 1792,.bad 1792,.bad 1536,.pressure 123145302336512,.bad 261]]
#time theorem proven7_117_0 : Complete 7 table7 [(c7_234,c7_2),(c7_234,c7_297),(c7_235,c7_47)] := complete_cert witness7_117_0 (by decide +kernel)
theorem segment7_117 : Complete 7 table7 seg7_117 := proven7_117_0
end Disk
