import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_14_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 47 917512 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 67 131080 131079,.bad 1792],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 80 917512 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 105 131080 131093,.bad 1792],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 121 917512 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 289,.bad 1792],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.give 166 131080 4718631,.give 167 917512 131074],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.pressure 12339,.bad 1538]]
#time theorem proven7_14_0 : Complete 7 table7 [(c7_28,c7_1),(c7_28,c7_4),(c7_28,c7_7),(c7_28,c7_14),(c7_28,c7_20),(c7_28,c7_33),(c7_28,c7_41),(c7_28,c7_71)] := complete_cert witness7_14_0 (by decide +kernel)
def witness7_14_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 773,.give 208 917512 131074],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 209 131080 393267,.bad 1538],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 773,.give 240 917512 131074],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.pressure 23604,.bad 1538],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 826,.bad 1538],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 773,.give 262 917512 131074],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 838,.bad 1538],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 773,.give 276 917512 131074]]
#time theorem proven7_14_8 : Complete 7 table7 [(c7_28,c7_72),(c7_28,c7_75),(c7_28,c7_113),(c7_28,c7_114),(c7_28,c7_118),(c7_28,c7_157),(c7_28,c7_162),(c7_28,c7_199)] := complete_cert witness7_14_8 (by decide +kernel)
def witness7_14_16 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 261,.pressure 861,.bad 1538],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 773,.give 290 917504 131074],[.bad 1536,.bad 1536,.bad 2560,.bad 773,.pressure 862,.bad 1538],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 2560,.pressure 8192]]
#time theorem proven7_14_16 : Complete 7 table7 [(c7_28,c7_224),(c7_28,c7_234),(c7_28,c7_250),(c7_29,c7_1)] := complete_cert witness7_14_16 (by decide +kernel)
theorem segment7_14 : Complete 7 table7 seg7_14 := (complete_union proven7_14_0 (complete_union proven7_14_8 proven7_14_16))
end Disk
