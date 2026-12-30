import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_32_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 261,.bad 264,.give 75 131072 5767168,.bad 1280],[.pressure 96757023257600,.bad 264,.bad 264,.bad 1792,.bad 1792,.pressure 14848],[.bad 261,.bad 261,.bad 773,.bad 2304,.pressure 19797,.bad 1536],[.bad 261,.bad 261,.bad 773,.bad 2304,.pressure 19797,.bad 1536],[.bad 261,.bad 261,.bad 2309,.bad 2304,.give 224 917504 10485760,.bad 1536],[.bad 266,.bad 264,.bad 2304,.bad 1792,.bad 1792,.pressure 22528],[.bad 773,.bad 773,.bad 2304,.bad 1792,.bad 1792,.pressure 24064],[.pressure 281474976734720,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.pressure 25600]]
#time theorem proven7_32_0 : Complete 7 table7 [(c7_64,c7_0),(c7_64,c7_40),(c7_64,c7_49),(c7_64,c7_50),(c7_64,c7_51),(c7_64,c7_132),(c7_64,c7_138),(c7_64,c7_177)] := complete_cert witness7_32_0 (by decide +kernel)
def witness7_32_8 : List (List Action) := [[.pressure 281474976734720,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.pressure 25600],[.pressure 413416372075520,.bad 2309,.bad 2304,.bad 1792,.bad 1792,.bad 1538],[.pressure 413416372075520,.bad 773,.bad 2304,.bad 1792,.bad 1792,.pressure 33280],[.pressure 466192930211840,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.pressure 36352]]
#time theorem proven7_32_8 : Complete 7 table7 [(c7_64,c7_180),(c7_64,c7_256),(c7_64,c7_257),(c7_64,c7_272)] := complete_cert witness7_32_8 (by decide +kernel)
theorem segment7_32 : Complete 7 table7 seg7_32 := (complete_union proven7_32_0 proven7_32_8)
end Disk
