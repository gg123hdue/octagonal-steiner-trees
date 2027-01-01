import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_78_0 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 96757023265280,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 123145302333440,.bad 2304],[.bad 261,.bad 261,.give 181 917504 131072,.bad 1280,.bad 1280,.bad 2560],[.bad 261,.bad 261,.give 220 917504 131072,.bad 1536,.bad 2560,.bad 2560],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 20992,.bad 261],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 24064,.bad 261],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 24064,.bad 261],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 27136,.bad 261]]
#time theorem proven7_78_0 : Complete 7 table7 [(c7_156,c7_46),(c7_156,c7_47),(c7_157,c7_2),(c7_157,c7_9),(c7_157,c7_245),(c7_157,c7_267),(c7_157,c7_268),(c7_157,c7_281)] := complete_cert witness7_78_0 (by decide +kernel)
def witness7_78_8 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 27136,.bad 261],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.pressure 30208,.bad 261],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 30208,.bad 261],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 30208,.bad 261]]
#time theorem proven7_78_8 : Complete 7 table7 [(c7_157,c7_282),(c7_157,c7_295),(c7_157,c7_296),(c7_157,c7_297)] := complete_cert witness7_78_8 (by decide +kernel)
theorem segment7_78 : Complete 7 table7 seg7_78 := (complete_union proven7_78_0 proven7_78_8)
end Disk
