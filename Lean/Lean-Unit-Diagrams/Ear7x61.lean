import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_61_0 : List (List Action) := [[.bad 2560,.bad 261,.bad 264,.bad 1792,.bad 1792,.give 143 917504 8126527],[.pressure 13312,.bad 776,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 13312,.bad 776,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 14848,.pressure 13312,.bad 1792,.bad 1792,.bad 1792,.bad 1792],[.pressure 16384,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 16384,.bad 776,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 17920,.bad 776,.bad 1792,.bad 1792,.bad 1792,.bad 1792],[.pressure 19456,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_61_0 : Complete 7 table7 [(c7_122,c7_0),(c7_122,c7_89),(c7_122,c7_90),(c7_122,c7_91),(c7_122,c7_134),(c7_122,c7_135),(c7_122,c7_137),(c7_122,c7_178)] := complete_cert witness7_61_0 (by decide +kernel)
def witness7_61_8 : List (List Action) := [[.pressure 19456,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 20992,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1792],[.pressure 22528,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 24064,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1792],[.bad 1536,.bad 2560,.bad 261,.give 144 131072 131072,.bad 1536,.bad 1536],[.bad 1536,.bad 1536,.pressure 23040,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 2560,.give 238 131080 131072,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 2560,.give 260 131072 131072,.bad 1792,.bad 1536,.bad 1536]]
#time theorem proven7_61_8 : Complete 7 table7 [(c7_122,c7_179),(c7_122,c7_181),(c7_122,c7_220),(c7_122,c7_222),(c7_123,c7_0),(c7_123,c7_27),(c7_123,c7_28),(c7_123,c7_54)] := complete_cert witness7_61_8 (by decide +kernel)
def witness7_61_16 : List (List Action) := [[.bad 1536,.bad 261,.bad 261,.pressure 29696,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.bad 261,.pressure 29696,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.bad 261,.pressure 29696,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.bad 261,.give 273 131072 131072,.bad 1536,.bad 1536],[.bad 1536,.bad 1536,.pressure 36864,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.pressure 36864,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.pressure 40448,.bad 1792,.bad 1536,.bad 1536]]
#time theorem proven7_61_16 : Complete 7 table7 [(c7_123,c7_84),(c7_123,c7_85),(c7_123,c7_86),(c7_123,c7_88),(c7_123,c7_196),(c7_123,c7_197),(c7_123,c7_231)] := complete_cert witness7_61_16 (by decide +kernel)
theorem segment7_61 : Complete 7 table7 seg7_61 := (complete_union proven7_61_0 (complete_union proven7_61_8 proven7_61_16))
end Disk
