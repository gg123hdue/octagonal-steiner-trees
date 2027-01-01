import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_125_0 : List (List Action) := [[.bad 1536,.pressure 10240,.bad 1792,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.pressure 11776,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.bad 1536,.pressure 70368744190976,.bad 1792,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.pressure 123145302327296,.bad 1792,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.pressure 19456,.bad 1792,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.pressure 22528,.bad 1792,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.pressure 228698418599936,.bad 1792,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.pressure 281474976736256,.bad 1792,.bad 1792,.bad 1536,.bad 1536]]
#time theorem proven7_125_0 : Complete 7 table7 [(c7_251,c7_3),(c7_251,c7_6),(c7_251,c7_11),(c7_251,c7_28),(c7_251,c7_68),(c7_251,c7_87),(c7_251,c7_109),(c7_251,c7_154)] := complete_cert witness7_125_0 (by decide +kernel)
theorem segment7_125 : Complete 7 table7 seg7_125 := proven7_125_0
end Disk
