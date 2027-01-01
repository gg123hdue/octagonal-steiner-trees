import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_36_0 : List (List Action) := [[.bad 261,.bad 261,.give 91 917504 131072,.bad 1280,.bad 1280,.bad 2560],[.bad 261,.bad 261,.give 135 917504 131072,.bad 1536,.bad 2560,.bad 2560],[.bad 261,.bad 264,.give 178 917504 131074,.bad 1536,.bad 2560,.bad 261],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 14848,.bad 261],[.bad 261,.bad 773,.give 285 917506 131074,.bad 1538,.bad 261,.bad 261],[.bad 2304,.bad 2304,.bad 2304,.pressure 28672,.bad 261,.bad 261],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 17920,.bad 773],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 17920,.bad 773]]
#time theorem proven7_36_0 : Complete 7 table7 [(c7_72,c7_2),(c7_72,c7_9),(c7_72,c7_23),(c7_72,c7_169),(c7_72,c7_187),(c7_72,c7_191),(c7_72,c7_212),(c7_72,c7_213)] := complete_cert witness7_36_0 (by decide +kernel)
def witness7_36_8 : List (List Action) := [[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 19456,.bad 773],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 20992,.bad 773],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 20992,.bad 773],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 20992,.bad 773],[.bad 2304,.bad 2304,.bad 2304,.pressure 34816,.bad 773,.bad 261],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 24064,.bad 773],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 24064,.bad 773],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 24064,.bad 773]]
#time theorem proven7_36_8 : Complete 7 table7 [(c7_72,c7_214),(c7_72,c7_243),(c7_72,c7_244),(c7_72,c7_245),(c7_72,c7_252),(c7_72,c7_265),(c7_72,c7_266),(c7_72,c7_267)] := complete_cert witness7_36_8 (by decide +kernel)
def witness7_36_16 : List (List Action) := [[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 24064,.bad 773],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 27136,.bad 773],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 27136,.bad 773],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 27136,.bad 773],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 27136,.bad 773],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.pressure 30208,.bad 773],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 30208,.bad 773],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 30208,.bad 773]]
#time theorem proven7_36_16 : Complete 7 table7 [(c7_72,c7_268),(c7_72,c7_279),(c7_72,c7_280),(c7_72,c7_281),(c7_72,c7_282),(c7_72,c7_292),(c7_72,c7_294),(c7_72,c7_295)] := complete_cert witness7_36_16 (by decide +kernel)
def witness7_36_24 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 30208,.bad 773],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 30208,.bad 773]]
#time theorem proven7_36_24 : Complete 7 table7 [(c7_72,c7_296),(c7_72,c7_297)] := complete_cert witness7_36_24 (by decide +kernel)
theorem segment7_36 : Complete 7 table7 seg7_36 := (complete_union (complete_union proven7_36_0 proven7_36_8) (complete_union proven7_36_16 proven7_36_24))
end Disk
