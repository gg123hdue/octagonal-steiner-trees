import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_60_0 : List (List Action) := [[.bad 2560,.bad 261,.bad 261,.bad 1792,.bad 1792,.give 141 917504 8126527],[.pressure 22528,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 24064,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 27136,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.bad 2560,.bad 261,.bad 264,.bad 1792,.bad 1792,.give 142 917504 8126527],[.pressure 16384,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 17920,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 19456,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_60_0 : Complete 7 table7 [(c7_120,c7_0),(c7_120,c7_135),(c7_120,c7_137),(c7_120,c7_181),(c7_121,c7_0),(c7_121,c7_90),(c7_121,c7_91),(c7_121,c7_134)] := complete_cert witness7_60_0 (by decide +kernel)
def witness7_60_8 : List (List Action) := [[.pressure 19456,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 20992,.bad 776,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 22528,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 24064,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_60_8 : Complete 7 table7 [(c7_121,c7_135),(c7_121,c7_137),(c7_121,c7_179),(c7_121,c7_181)] := complete_cert witness7_60_8 (by decide +kernel)
theorem segment7_60 : Complete 7 table7 seg7_60 := (complete_union proven7_60_0 proven7_60_8)
end Disk
