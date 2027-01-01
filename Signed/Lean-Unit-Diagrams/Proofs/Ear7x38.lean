import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_38_0 : List (List Action) := [[.bad 261,.pressure 14336,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 261,.pressure 22016,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.pressure 5632,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 0,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 13312,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 13312,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 0,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536],[.pressure 20992,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_38_0 : Complete 7 table7 [(c7_76,c7_9),(c7_76,c7_64),(c7_77,c7_40),(c7_77,c7_130),(c7_77,c7_132),(c7_77,c7_136),(c7_77,c7_232),(c7_77,c7_233)] := complete_cert witness7_38_0 (by decide +kernel)
theorem segment7_38 : Complete 7 table7 seg7_38 := proven7_38_0
end Disk
