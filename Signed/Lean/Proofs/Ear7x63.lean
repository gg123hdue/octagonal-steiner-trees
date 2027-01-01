import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_63_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 5632,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744186368,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 123145302322688,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 175921860469760,.bad 264,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 264,.bad 1792,.bad 1792]]
#time theorem proven7_63_0 : Complete 7 table7 [(c7_126,c7_4),(c7_126,c7_14),(c7_126,c7_33),(c7_126,c7_61),(c7_126,c7_97),(c7_126,c7_98),(c7_126,c7_99),(c7_126,c7_102)] := complete_cert witness7_63_0 (by decide +kernel)
def witness7_63_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 19456,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 20992,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 307863255799808,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 334251534867968,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 360639813936128,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 571746046481408,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 2560,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744183296,.bad 1792,.bad 1536]]
#time theorem proven7_63_8 : Complete 7 table7 [(c7_126,c7_113),(c7_126,c7_156),(c7_126,c7_161),(c7_126,c7_200),(c7_126,c7_205),(c7_126,c7_298),(c7_127,c7_4),(c7_127,c7_14)] := complete_cert witness7_63_8 (by decide +kernel)
def witness7_63_16 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 175921860469760,.bad 264,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 16384,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 17920,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 334251534864896,.bad 1792,.bad 1536]]
#time theorem proven7_63_16 : Complete 7 table7 [(c7_127,c7_61),(c7_127,c7_97),(c7_127,c7_98),(c7_127,c7_99),(c7_127,c7_102),(c7_127,c7_113),(c7_127,c7_156),(c7_127,c7_200)] := complete_cert witness7_63_16 (by decide +kernel)
theorem segment7_63 : Complete 7 table7 seg7_63 := (complete_union proven7_63_0 (complete_union proven7_63_8 proven7_63_16))
end Disk
