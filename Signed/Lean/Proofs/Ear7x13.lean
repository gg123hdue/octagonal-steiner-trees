import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_13_0 : List (List Action) := [[.bad 1792,.bad 1792,.pressure 228698418595328,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1792,.pressure 228698418595328,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 4096,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 7168,.bad 264,.bad 1792],[.bad 1792,.bad 1792,.pressure 123145302319616,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1792,.pressure 123145302319616,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1792,.pressure 175921860455936,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1792,.pressure 175921860455936,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_13_0 : Complete 7 table7 [(c7_26,c7_97),(c7_26,c7_98),(c7_27,c7_14),(c7_27,c7_33),(c7_27,c7_34),(c7_27,c7_35),(c7_27,c7_60),(c7_27,c7_61)] := complete_cert witness7_13_0 (by decide +kernel)
def witness7_13_8 : List (List Action) := [[.bad 1792,.bad 1792,.pressure 175921860455936,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1792,.pressure 228698418592256,.bad 773,.bad 264,.bad 1792],[.bad 1792,.bad 1792,.pressure 228698418592256,.bad 773,.bad 264,.bad 1792],[.bad 1792,.bad 1792,.pressure 228698418592256,.bad 773,.bad 264,.bad 1792],[.bad 1792,.bad 1792,.pressure 228698418592256,.bad 773,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 2560,.pressure 13312,.bad 1794,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 14848,.bad 1794,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 17920,.bad 1794,.bad 1792]]
#time theorem proven7_13_8 : Complete 7 table7 [(c7_27,c7_63),(c7_27,c7_97),(c7_27,c7_98),(c7_27,c7_99),(c7_27,c7_102),(c7_27,c7_114),(c7_27,c7_118),(c7_27,c7_162)] := complete_cert witness7_13_8 (by decide +kernel)
def witness7_13_16 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.pressure 24064,.bad 2304,.bad 1792]]
#time theorem proven7_13_16 : Complete 7 table7 [(c7_27,c7_250)] := complete_cert witness7_13_16 (by decide +kernel)
theorem segment7_13 : Complete 7 table7 seg7_13 := (complete_union proven7_13_0 (complete_union proven7_13_8 proven7_13_16))
end Disk
