import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_82_0 : List (List Action) := [[.pressure 27136,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.bad 2560,.bad 2560,.bad 261,.bad 264,.pressure 18944,.bad 1536]]
#time theorem proven7_82_0 : Complete 7 table7 [(c7_164,c7_137),(c7_164,c7_181),(c7_165,c7_0)] := complete_cert witness7_82_0 (by decide +kernel)
theorem segment7_82 : Complete 7 table7 seg7_82 := proven7_82_0
end Disk
