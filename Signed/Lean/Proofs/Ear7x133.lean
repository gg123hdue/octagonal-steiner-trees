import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_133_0 : List (List Action) := [[.pressure 22528,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 24064,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 25600,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 25600,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 27136,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 28672,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 28672,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_133_0 : Complete 7 table7 [(c7_266,c7_135),(c7_266,c7_137),(c7_266,c7_178),(c7_266,c7_179),(c7_266,c7_181),(c7_266,c7_219),(c7_266,c7_220),(c7_266,c7_222)] := complete_cert witness7_133_0 (by decide +kernel)
def witness7_133_8 : List (List Action) := [[.pressure 31744,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 33280,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 19456,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 19456,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 20992,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 22528,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 22528,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 24064,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_133_8 : Complete 7 table7 [(c7_266,c7_247),(c7_266,c7_248),(c7_267,c7_134),(c7_267,c7_135),(c7_267,c7_137),(c7_267,c7_178),(c7_267,c7_179),(c7_267,c7_181)] := complete_cert witness7_133_8 (by decide +kernel)
def witness7_133_16 : List (List Action) := [[.pressure 25600,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 25600,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 27136,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 28672,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 30208,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_133_16 : Complete 7 table7 [(c7_267,c7_219),(c7_267,c7_220),(c7_267,c7_222),(c7_267,c7_247),(c7_267,c7_248)] := complete_cert witness7_133_16 (by decide +kernel)
theorem segment7_133 : Complete 7 table7 seg7_133 := (complete_union proven7_133_0 (complete_union proven7_133_8 proven7_133_16))
end Disk
