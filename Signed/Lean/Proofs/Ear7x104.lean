import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_104_0 : List (List Action) := [[.pressure 27136,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 28672,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 31744,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 33280,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.bad 2560,.bad 2560,.bad 261,.bad 264,.give 225 917504 11272192,.bad 1536],[.bad 2560,.bad 773,.bad 264,.bad 1792,.bad 1792,.pressure 27136],[.pressure 16384,.bad 264,.bad 264,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_104_0 : Complete 7 table7 [(c7_208,c7_137),(c7_208,c7_179),(c7_208,c7_181),(c7_208,c7_220),(c7_208,c7_222),(c7_209,c7_0),(c7_209,c7_138),(c7_209,c7_177)] := complete_cert witness7_104_0 (by decide +kernel)
def witness7_104_8 : List (List Action) := [[.pressure 16384,.bad 773,.bad 264,.bad 1792,.bad 1792,.bad 1536],[.bad 773,.bad 773,.bad 2304,.bad 1792,.bad 1792,.pressure 36352],[.pressure 27136,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_104_8 : Complete 7 table7 [(c7_209,c7_180),(c7_209,c7_257),(c7_209,c7_272)] := complete_cert witness7_104_8 (by decide +kernel)
theorem segment7_104 : Complete 7 table7 seg7_104 := (complete_union proven7_104_0 proven7_104_8)
end Disk
