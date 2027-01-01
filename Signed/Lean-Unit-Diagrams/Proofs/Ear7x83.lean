import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_83_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 261,.bad 264,.pressure 19019,.bad 1536],[.pressure 96757023257600,.bad 264,.bad 264,.bad 1792,.bad 1792,.bad 1536],[.pressure 281474976734720,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 413416372075520,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536],[.pressure 22528,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 24064,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 25600,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 25600,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_83_0 : Complete 7 table7 [(c7_166,c7_0),(c7_166,c7_40),(c7_166,c7_177),(c7_166,c7_256),(c7_167,c7_135),(c7_167,c7_137),(c7_167,c7_178),(c7_167,c7_179)] := complete_cert witness7_83_0 (by decide +kernel)
def witness7_83_8 : List (List Action) := [[.pressure 27136,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_83_8 : Complete 7 table7 [(c7_167,c7_181),(c7_167,c7_222)] := complete_cert witness7_83_8 (by decide +kernel)
theorem segment7_83 : Complete 7 table7 seg7_83 := (complete_union proven7_83_0 proven7_83_8)
end Disk
