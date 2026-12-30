import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_22_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 261,.bad 264,.give 59 917504 131072,.bad 1280],[.bad 2560,.bad 2560,.bad 261,.bad 264,.give 96 917504 131072,.bad 1536],[.bad 2560,.bad 261,.bad 261,.bad 1792,.bad 1792,.give 60 917504 4718631],[.pressure 14848,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.bad 261,.bad 261,.bad 2304,.bad 1792,.bad 1792,.pressure 22528],[.bad 261,.bad 261,.bad 2304,.bad 1792,.bad 1792,.pressure 22528],[.bad 261,.bad 261,.bad 2304,.bad 1792,.bad 1792,.pressure 22528],[.bad 261,.bad 261,.bad 2304,.bad 1792,.bad 1792,.pressure 23042]]
#time theorem proven7_22_0 : Complete 7 table7 [(c7_44,c7_0),(c7_44,c7_6),(c7_45,c7_0),(c7_45,c7_54),(c7_45,c7_84),(c7_45,c7_85),(c7_45,c7_86),(c7_45,c7_88)] := complete_cert witness7_22_0 (by decide +kernel)
def witness7_22_8 : List (List Action) := [[.pressure 27136,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_22_8 : Complete 7 table7 [(c7_45,c7_231)] := complete_cert witness7_22_8 (by decide +kernel)
theorem segment7_22 : Complete 7 table7 seg7_22 := (complete_union proven7_22_0 proven7_22_8)
end Disk
