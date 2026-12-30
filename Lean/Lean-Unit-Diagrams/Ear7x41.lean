import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_41_0 : List (List Action) := [[.bad 1536,.bad 2560,.bad 261,.give 101 131080 131072,.give 102 917504 6553651,.bad 1536],[.bad 1536,.bad 2560,.pressure 9216,.bad 1792,.bad 1792,.bad 1536],[.bad 1536,.bad 2560,.give 203 131080 131072,.bad 1792,.bad 1792,.bad 1536],[.bad 1536,.bad 2560,.give 237 131080 131117,.bad 1792,.bad 1792,.bad 1536],[.bad 1538,.bad 261,.bad 261,.pressure 15106,.bad 1538,.bad 2560],[.bad 1538,.bad 261,.bad 261,.pressure 15106,.bad 1538,.bad 2560],[.bad 1538,.bad 261,.bad 261,.give 259 917512 131074,.bad 1538,.bad 2560],[.bad 1538,.bad 261,.pressure 19968,.bad 2304,.bad 1538,.bad 1536]]
#time theorem proven7_41_0 : Complete 7 table7 [(c7_82,c7_0),(c7_82,c7_27),(c7_82,c7_28),(c7_82,c7_54),(c7_82,c7_85),(c7_82,c7_86),(c7_82,c7_88),(c7_82,c7_153)] := complete_cert witness7_41_0 (by decide +kernel)
def witness7_41_8 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 123145302319872,.bad 261,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302319872,.bad 261,.bad 1792,.bad 1792]]
#time theorem proven7_41_8 : Complete 7 table7 [(c7_83,c7_34),(c7_83,c7_35)] := complete_cert witness7_41_8 (by decide +kernel)
theorem segment7_41 : Complete 7 table7 seg7_41 := (complete_union proven7_41_0 proven7_41_8)
end Disk
