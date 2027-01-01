import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_53_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 261,.bad 264,.pressure 14393,.bad 1536],[.pressure 8704,.bad 261,.bad 264,.bad 1792,.bad 1792,.bad 1536],[.pressure 11776,.bad 2304,.bad 264,.bad 1792,.bad 1792,.bad 1536],[.pressure 19456,.bad 261,.bad 2304,.bad 1792,.bad 1792,.bad 1792],[.pressure 19456,.bad 261,.bad 2304,.bad 1792,.bad 1792,.bad 1792],[.pressure 30208,.bad 261,.bad 2304,.bad 1792,.bad 1792,.bad 1538],[.pressure 33280,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1792],[.bad 1792,.bad 1536,.pressure 175921860466688,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_53_0 : Complete 7 table7 [(c7_106,c7_0),(c7_106,c7_69),(c7_106,c7_111),(c7_106,c7_217),(c7_106,c7_221),(c7_106,c7_286),(c7_106,c7_299),(c7_107,c7_60)] := complete_cert witness7_53_0 (by decide +kernel)
def witness7_53_8 : List (List Action) := [[.bad 1792,.bad 1536,.pressure 175921860466688,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 175921860466688,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 387028093011968,.bad 264,.bad 1792,.bad 1792]]
#time theorem proven7_53_8 : Complete 7 table7 [(c7_107,c7_61),(c7_107,c7_63),(c7_107,c7_238)] := complete_cert witness7_53_8 (by decide +kernel)
theorem segment7_53 : Complete 7 table7 seg7_53 := (complete_union proven7_53_0 proven7_53_8)
end Disk
