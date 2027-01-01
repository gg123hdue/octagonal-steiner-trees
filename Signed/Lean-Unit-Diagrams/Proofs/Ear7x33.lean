import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_33_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 261,.bad 264,.pressure 10752,.bad 1536],[.bad 2560,.bad 2560,.bad 261,.bad 264,.give 76 131072 5767213,.bad 1536],[.pressure 5632,.bad 264,.bad 264,.bad 1792,.bad 1792,.bad 1536],[.bad 266,.bad 264,.bad 2304,.bad 1792,.bad 1792,.pressure 14848],[.bad 773,.bad 773,.bad 2304,.bad 1792,.bad 1792,.pressure 16384],[.pressure 16384,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536],[.pressure 16384,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536],[.pressure 24064,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_33_0 : Complete 7 table7 [(c7_66,c7_0),(c7_67,c7_0),(c7_67,c7_40),(c7_67,c7_132),(c7_67,c7_138),(c7_67,c7_177),(c7_67,c7_180),(c7_67,c7_256)] := complete_cert witness7_33_0 (by decide +kernel)
def witness7_33_8 : List (List Action) := [[.pressure 27136,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_33_8 : Complete 7 table7 [(c7_67,c7_272)] := complete_cert witness7_33_8 (by decide +kernel)
theorem segment7_33 : Complete 7 table7 seg7_33 := (complete_union proven7_33_0 proven7_33_8)
end Disk
