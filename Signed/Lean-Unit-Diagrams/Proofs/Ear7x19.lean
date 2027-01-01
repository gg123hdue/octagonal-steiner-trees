import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_19_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 4096,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 123145302321152,.bad 261,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302321152,.bad 261,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 11776,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 202310139525632,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 387028093002752,.bad 2304,.bad 2304,.bad 1792]]
#time theorem proven7_19_0 : Complete 7 table7 [(c7_39,c7_14),(c7_39,c7_34),(c7_39,c7_35),(c7_39,c7_75),(c7_39,c7_76),(c7_39,c7_225)] := complete_cert witness7_19_0 (by decide +kernel)
theorem segment7_19 : Complete 7 table7 seg7_19 := proven7_19_0
end Disk
