import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_107_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 5632,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744186368,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 123145302322688,.bad 1792,.bad 1536]]
#time theorem proven7_107_0 : Complete 7 table7 [(c7_215,c7_4),(c7_215,c7_14),(c7_215,c7_33)] := complete_cert witness7_107_0 (by decide +kernel)
theorem segment7_107 : Complete 7 table7 seg7_107 := proven7_107_0
end Disk
