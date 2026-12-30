import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_27_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 82 131080 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 106 131080 131079,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 122 917512 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 149 131080 131093,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 168 917512 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 289,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 210 917512 131072],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.give 241 131080 6291458,.give 242 917512 131074]]
#time theorem proven7_27_0 : Complete 7 table7 [(c7_54,c7_1),(c7_54,c7_4),(c7_54,c7_7),(c7_54,c7_14),(c7_54,c7_20),(c7_54,c7_33),(c7_54,c7_41),(c7_54,c7_72)] := complete_cert witness7_27_0 (by decide +kernel)
def witness7_27_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.pressure 15423,.bad 1538],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 773,.give 263 917504 131074],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 264 131080 393279,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 773,.give 277 917504 131074],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.pressure 18501,.bad 1538],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 838,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 773,.give 291 917504 131074],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 850,.bad 1536]]
#time theorem proven7_27_8 : Complete 7 table7 [(c7_54,c7_112),(c7_54,c7_113),(c7_54,c7_117),(c7_54,c7_157),(c7_54,c7_158),(c7_54,c7_162),(c7_54,c7_199),(c7_54,c7_205)] := complete_cert witness7_27_8 (by decide +kernel)
def witness7_27_16 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.pressure 885,.bad 1538],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.pressure 886,.bad 1538]]
#time theorem proven7_27_16 : Complete 7 table7 [(c7_54,c7_270),(c7_54,c7_284)] := complete_cert witness7_27_16 (by decide +kernel)
theorem segment7_27 : Complete 7 table7 seg7_27 := (complete_union proven7_27_0 (complete_union proven7_27_8 proven7_27_16))
end Disk
