import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_59_0 : List (List Action) := [[.bad 2560,.give 138 131080 131072,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 2560,.give 180 131080 131072,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 261,.give 257 131080 131072,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.give 272 917512 131072,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.pressure 27136,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_59_0 : Complete 7 table7 [(c7_118,c7_2),(c7_118,c7_9),(c7_118,c7_64),(c7_118,c7_104),(c7_119,c7_137)] := complete_cert witness7_59_0 (by decide +kernel)
theorem segment7_59 : Complete 7 table7 seg7_59 := proven7_59_0
end Disk
