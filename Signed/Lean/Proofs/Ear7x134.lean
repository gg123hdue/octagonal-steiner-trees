import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_134_0 : List (List Action) := [[.pressure 16384,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 16384,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 17920,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 19456,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 19456,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 20992,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 22528,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 22528,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_134_0 : Complete 7 table7 [(c7_268,c7_134),(c7_268,c7_135),(c7_268,c7_137),(c7_268,c7_178),(c7_268,c7_179),(c7_268,c7_181),(c7_268,c7_219),(c7_268,c7_220)] := complete_cert witness7_134_0 (by decide +kernel)
def witness7_134_8 : List (List Action) := [[.pressure 24064,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 25600,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 27136,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_134_8 : Complete 7 table7 [(c7_268,c7_222),(c7_268,c7_247),(c7_268,c7_248)] := complete_cert witness7_134_8 (by decide +kernel)
theorem segment7_134 : Complete 7 table7 seg7_134 := (complete_union proven7_134_0 proven7_134_8)
end Disk
