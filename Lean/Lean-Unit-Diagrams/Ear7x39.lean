import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_39_0 : List (List Action) := [[.bad 2560,.bad 261,.bad 261,.bad 1792,.bad 1792,.give 97 917504 6291501],[.pressure 20992,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.bad 2560,.bad 261,.bad 264,.bad 1792,.bad 1792,.give 98 917504 6553651],[.pressure 16384,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 17920,.bad 776,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 20992,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 776,.bad 1792,.bad 1792,.bad 1792,.bad 1792],[.pressure 33280,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_39_0 : Complete 7 table7 [(c7_78,c7_0),(c7_78,c7_91),(c7_79,c7_0),(c7_79,c7_90),(c7_79,c7_91),(c7_79,c7_137),(c7_79,c7_255),(c7_79,c7_271)] := complete_cert witness7_39_0 (by decide +kernel)
def witness7_39_8 : List (List Action) := [[.pressure 36352,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_39_8 : Complete 7 table7 [(c7_79,c7_285)] := complete_cert witness7_39_8 (by decide +kernel)
theorem segment7_39 : Complete 7 table7 seg7_39 := (complete_union proven7_39_0 proven7_39_8)
end Disk
