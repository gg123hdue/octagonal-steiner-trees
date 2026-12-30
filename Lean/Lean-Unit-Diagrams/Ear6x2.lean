import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_2_0 : List (List Action) := [[.bad 261,.bad 261,.bad 264,.give 7 131072 131072,.bad 1280,.bad 1536],[.give 12 917504 131087,.bad 2560,.bad 2560,.bad 261,.bad 264,.bad 1792],[.bad 1792,.pressure 7168,.bad 2304,.bad 2304,.bad 1794,.bad 1792],[.bad 2304,.pressure 14848,.bad 2304,.bad 2304,.bad 2304,.bad 2304]]
#time theorem proven6_2_0 : Complete 6 table6 [(c6_4,c6_0),(c6_5,c6_1),(c6_5,c6_32),(c6_5,c6_47)] := complete_cert witness6_2_0 (by decide +kernel)
theorem segment6_2 : Complete 6 table6 seg6_2 := proven6_2_0
end Disk
