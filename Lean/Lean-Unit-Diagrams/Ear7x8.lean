import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_8_0 : List (List Action) := [[.pressure 0,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536],[.pressure 5632,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536],[.pressure 0,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536],[.pressure 13312,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1792],[.pressure 13312,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536],[.pressure 16384,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 24064,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536],[.bad 1536,.bad 2560,.bad 261,.give 22 131080 131072,.bad 1536,.bad 1536]]
#time theorem proven7_8_0 : Complete 7 table7 [(c7_16,c7_38),(c7_16,c7_40),(c7_16,c7_130),(c7_16,c7_132),(c7_16,c7_136),(c7_16,c7_177),(c7_16,c7_256),(c7_17,c7_0)] := complete_cert witness7_8_0 (by decide +kernel)
def witness7_8_8 : List (List Action) := [[.bad 1536,.bad 261,.bad 261,.give 42 917512 131072,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.bad 261,.give 73 917512 131074,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.pressure 21306,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.give 223 131080 393285,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.give 249 393224 393297,.bad 1792,.bad 1536,.bad 1536]]
#time theorem proven7_8_8 : Complete 7 table7 [(c7_17,c7_6),(c7_17,c7_19),(c7_17,c7_135),(c7_17,c7_137),(c7_17,c7_181)] := complete_cert witness7_8_8 (by decide +kernel)
theorem segment7_8 : Complete 7 table7 seg7_8 := (complete_union proven7_8_0 proven7_8_8)
end Disk
