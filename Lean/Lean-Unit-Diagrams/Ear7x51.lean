import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_51_0 : List (List Action) := [[.bad 2560,.pressure 14336,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.pressure 15104,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 2560,.pressure 15872,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 261,.pressure 29696,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.pressure 32000,.bad 1538,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 32768,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 2560,.bad 2560,.bad 261,.bad 264,.give 117 131072 7340032,.bad 1280],[.pressure 149533581396992,.bad 261,.bad 264,.bad 1792,.bad 1792,.bad 1792]]
#time theorem proven7_51_0 : Complete 7 table7 [(c7_102,c7_2),(c7_102,c7_5),(c7_102,c7_9),(c7_102,c7_147),(c7_102,c7_170),(c7_102,c7_189),(c7_103,c7_0),(c7_103,c7_69)] := complete_cert witness7_51_0 (by decide +kernel)
def witness7_51_8 : List (List Action) := [[.pressure 149533581396992,.bad 261,.bad 264,.bad 1792,.bad 1792,.bad 1792],[.bad 261,.bad 261,.bad 261,.bad 264,.pressure 25965,.bad 1536],[.bad 261,.bad 261,.bad 261,.bad 264,.pressure 25965,.bad 1536],[.bad 261,.bad 261,.bad 261,.bad 264,.pressure 25965,.bad 1536],[.bad 261,.bad 261,.bad 261,.bad 264,.give 270 917504 13631488,.bad 1536],[.pressure 202310139533312,.bad 2304,.bad 264,.bad 1792,.bad 1792,.bad 1792],[.pressure 334251534874112,.bad 261,.bad 2304,.bad 1792,.bad 1792,.bad 1538],[.bad 773,.bad 261,.bad 2304,.bad 1792,.bad 1792,.pressure 31744]]
#time theorem proven7_51_8 : Complete 7 table7 [(c7_103,c7_70),(c7_103,c7_84),(c7_103,c7_85),(c7_103,c7_86),(c7_103,c7_88),(c7_103,c7_111),(c7_103,c7_217),(c7_103,c7_218)] := complete_cert witness7_51_8 (by decide +kernel)
def witness7_51_16 : List (List Action) := [[.pressure 334251534874112,.bad 261,.bad 2304,.bad 1792,.bad 1792,.bad 1794],[.pressure 518969488351232,.bad 261,.bad 2304,.bad 1792,.bad 1792,.bad 1538],[.pressure 518969488351232,.bad 261,.bad 2304,.bad 1792,.bad 1792,.bad 1794],[.pressure 571746046487552,.bad 2306,.bad 2304,.bad 1792,.bad 1792,.bad 1794]]
#time theorem proven7_51_16 : Complete 7 table7 [(c7_103,c7_221),(c7_103,c7_286),(c7_103,c7_287),(c7_103,c7_299)] := complete_cert witness7_51_16 (by decide +kernel)
theorem segment7_51 : Complete 7 table7 seg7_51 := (complete_union proven7_51_0 (complete_union proven7_51_8 proven7_51_16))
end Disk
