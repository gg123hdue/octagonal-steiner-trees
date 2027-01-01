import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_31_0 : List (List Action) := [[.bad 2560,.pressure 11264,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.pressure 12032,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 2560,.pressure 12800,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.pressure 15360],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.pressure 22784],[.bad 261,.pressure 23552,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.pressure 26112,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.bad 773],[.bad 261,.pressure 26624,.bad 1536,.bad 1536,.bad 1536,.bad 261]]
#time theorem proven7_31_0 : Complete 7 table7 [(c7_63,c7_2),(c7_63,c7_5),(c7_63,c7_9),(c7_63,c7_80),(c7_63,c7_82),(c7_63,c7_103),(c7_63,c7_123),(c7_63,c7_148)] := complete_cert witness7_31_0 (by decide +kernel)
theorem segment7_31 : Complete 7 table7 seg7_31 := proven7_31_0
end Disk
