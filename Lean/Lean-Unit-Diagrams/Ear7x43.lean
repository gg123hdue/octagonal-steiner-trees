import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_43_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 2560,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744183296,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 13312,.bad 1800,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 14848,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 255086697660416,.bad 1792,.bad 1536]]
#time theorem proven7_43_0 : Complete 7 table7 [(c7_86,c7_4),(c7_86,c7_14),(c7_86,c7_60),(c7_86,c7_61),(c7_86,c7_63),(c7_86,c7_72),(c7_86,c7_112),(c7_86,c7_117)] := complete_cert witness7_43_0 (by decide +kernel)
def witness7_43_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 281474976728576,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 307863255796736,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 466192930205696,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 518969488342016,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 211 131080 131072]]
#time theorem proven7_43_8 : Complete 7 table7 [(c7_86,c7_158),(c7_86,c7_162),(c7_86,c7_270),(c7_86,c7_284),(c7_87,c7_20)] := complete_cert witness7_43_8 (by decide +kernel)
theorem segment7_43 : Complete 7 table7 seg7_43 := (complete_union proven7_43_0 proven7_43_8)
end Disk
