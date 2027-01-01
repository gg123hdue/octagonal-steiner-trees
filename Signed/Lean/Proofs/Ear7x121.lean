import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_121_0 : List (List Action) := [[.pressure 28672,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 31744,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 31744,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 33280,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 34816,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 36352,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 22528,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_121_0 : Complete 7 table7 [(c7_242,c7_179),(c7_242,c7_181),(c7_242,c7_219),(c7_242,c7_220),(c7_242,c7_222),(c7_242,c7_247),(c7_242,c7_248),(c7_243,c7_135)] := complete_cert witness7_121_0 (by decide +kernel)
def witness7_121_8 : List (List Action) := [[.pressure 24064,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 25600,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 25600,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 27136,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 28672,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 28672,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 31744,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_121_8 : Complete 7 table7 [(c7_243,c7_137),(c7_243,c7_178),(c7_243,c7_179),(c7_243,c7_181),(c7_243,c7_219),(c7_243,c7_220),(c7_243,c7_222),(c7_243,c7_247)] := complete_cert witness7_121_8 (by decide +kernel)
def witness7_121_16 : List (List Action) := [[.pressure 33280,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_121_16 : Complete 7 table7 [(c7_243,c7_248)] := complete_cert witness7_121_16 (by decide +kernel)
theorem segment7_121 : Complete 7 table7 seg7_121 := (complete_union proven7_121_0 (complete_union proven7_121_8 proven7_121_16))
end Disk
