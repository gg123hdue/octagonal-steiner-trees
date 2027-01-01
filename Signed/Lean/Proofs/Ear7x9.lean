import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_9_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 123145302321152,.bad 2304,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302321152,.bad 2304,.bad 1792,.bad 1792],[.give 36 917504 131072,.bad 1280,.bad 2560,.bad 2560,.bad 261,.bad 264],[.bad 1536,.bad 1536,.pressure 8704,.bad 261,.bad 264,.bad 1792],[.bad 1792,.pressure 228698418595328,.bad 2560,.bad 261,.bad 2304,.bad 2304],[.bad 1536,.bad 1536,.pressure 11776,.bad 261,.bad 2304,.bad 1792],[.bad 1792,.pressure 281474976731648,.bad 261,.bad 261,.bad 2304,.bad 2304],[.bad 1792,.pressure 281474976731648,.bad 261,.bad 261,.bad 2304,.bad 2304]]
#time theorem proven7_9_0 : Complete 7 table7 [(c7_18,c7_34),(c7_18,c7_35),(c7_19,c7_1),(c7_19,c7_74),(c7_19,c7_102),(c7_19,c7_115),(c7_19,c7_142),(c7_19,c7_143)] := complete_cert witness7_9_0 (by decide +kernel)
def witness7_9_8 : List (List Action) := [[.bad 1792,.pressure 281474976731648,.bad 261,.bad 261,.bad 2304,.bad 2304],[.bad 1792,.pressure 334251534867968,.bad 261,.bad 261,.bad 2304,.bad 2304],[.bad 1792,.pressure 334251534867968,.bad 261,.bad 261,.bad 2304,.bad 2304],[.bad 1792,.pressure 334251534867968,.bad 261,.bad 261,.bad 2304,.bad 2304]]
#time theorem proven7_9_8 : Complete 7 table7 [(c7_19,c7_146),(c7_19,c7_183),(c7_19,c7_184),(c7_19,c7_186)] := complete_cert witness7_9_8 (by decide +kernel)
theorem segment7_9 : Complete 7 table7 seg7_9 := (complete_union proven7_9_0 proven7_9_8)
end Disk
