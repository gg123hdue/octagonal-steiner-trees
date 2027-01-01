import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_52_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 261,.bad 264,.give 118 917504 131072,.bad 1280],[.bad 2560,.bad 261,.bad 773,.bad 264,.pressure 353,.bad 1536],[.bad 2560,.bad 261,.bad 773,.bad 264,.pressure 353,.bad 1536],[.bad 2560,.bad 261,.bad 264,.bad 264,.give 250 917504 131072,.bad 1536],[.pressure 27136,.bad 264,.bad 2304,.bad 1792,.bad 1792,.bad 1536],[.bad 2560,.bad 2560,.bad 261,.bad 264,.pressure 13824,.bad 1536],[.bad 2560,.bad 261,.bad 264,.bad 264,.pressure 23040,.bad 1536]]
#time theorem proven7_52_0 : Complete 7 table7 [(c7_104,c7_0),(c7_104,c7_49),(c7_104,c7_50),(c7_104,c7_51),(c7_104,c7_272),(c7_105,c7_0),(c7_105,c7_51)] := complete_cert witness7_52_0 (by decide +kernel)
theorem segment7_52 : Complete 7 table7 seg7_52 := proven7_52_0
end Disk
