import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_11_0 : List (List Action) := [[.bad 261,.bad 261,.give 29 917504 3407899,.bad 1536,.bad 2560,.bad 261],[.bad 2560,.bad 2560,.bad 261,.bad 264,.give 33 917504 131072,.bad 1280],[.bad 2560,.bad 261,.bad 264,.bad 264,.give 58 917504 131072,.bad 1536],[.bad 261,.bad 261,.bad 773,.bad 264,.give 95 917504 131072,.bad 1536],[.pressure 11776,.bad 264,.bad 2304,.bad 1792,.bad 1792,.bad 1538],[.pressure 14848,.bad 2309,.bad 2304,.bad 1792,.bad 1792,.bad 1538]]
#time theorem proven7_11_0 : Complete 7 table7 [(c7_22,c7_2),(c7_23,c7_0),(c7_23,c7_6),(c7_23,c7_19),(c7_23,c7_111),(c7_23,c7_155)] := complete_cert witness7_11_0 (by decide +kernel)
theorem segment7_11 : Complete 7 table7 seg7_11 := proven7_11_0
end Disk
