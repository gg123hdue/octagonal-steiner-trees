import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_65_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 4096,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 123145302319872,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302319872,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 11776,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 202310139524352,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_65_0 : Complete 7 table7 [(c7_131,c7_14),(c7_131,c7_34),(c7_131,c7_35),(c7_131,c7_75),(c7_131,c7_76)] := complete_cert witness7_65_0 (by decide +kernel)
theorem segment7_65 : Complete 7 table7 seg7_65 := proven7_65_0
end Disk
