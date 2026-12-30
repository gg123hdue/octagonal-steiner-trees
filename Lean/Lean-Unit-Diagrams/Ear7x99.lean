import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_99_0 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 149533581404672,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 149533581404672,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 175921860472832,.bad 2304],[.bad 261,.bad 261,.give 222 917504 131072,.bad 1280,.bad 1280,.bad 2560],[.bad 261,.bad 261,.give 247 917504 131072,.bad 1536,.bad 2560,.bad 2560],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 24064,.bad 261],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 27136,.bad 261],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.pressure 30208,.bad 261]]
#time theorem proven7_99_0 : Complete 7 table7 [(c7_198,c7_79),(c7_198,c7_80),(c7_198,c7_82),(c7_199,c7_2),(c7_199,c7_9),(c7_199,c7_268),(c7_199,c7_282),(c7_199,c7_296)] := complete_cert witness7_99_0 (by decide +kernel)
def witness7_99_8 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 30208,.bad 261]]
#time theorem proven7_99_8 : Complete 7 table7 [(c7_199,c7_297)] := complete_cert witness7_99_8 (by decide +kernel)
theorem segment7_99 : Complete 7 table7 seg7_99 := (complete_union proven7_99_0 proven7_99_8)
end Disk
