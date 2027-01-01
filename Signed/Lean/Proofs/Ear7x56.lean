import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_56_0 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 70368744194048,.bad 2304],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.pressure 17920,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 96757023262208,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 123145302330368,.bad 2304],[.bad 261,.bad 261,.give 137 917504 131072,.bad 1280,.bad 1280,.bad 2560],[.bad 261,.bad 261,.give 179 917504 131072,.bad 1536,.bad 2560,.bad 2560],[.bad 261,.bad 261,.give 219 917504 131074,.bad 1536,.bad 2560,.bad 2560],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 17920,.bad 261]]
#time theorem proven7_56_0 : Complete 7 table7 [(c7_112,c7_25),(c7_112,c7_45),(c7_112,c7_46),(c7_112,c7_47),(c7_113,c7_2),(c7_113,c7_9),(c7_113,c7_23),(c7_113,c7_213)] := complete_cert witness7_56_0 (by decide +kernel)
def witness7_56_8 : List (List Action) := [[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 19456,.bad 261],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 20992,.bad 261],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 20992,.bad 261],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 24064,.bad 773],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 24064,.bad 773],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 24064,.bad 773],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 27136,.bad 773],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 27136,.bad 773]]
#time theorem proven7_56_8 : Complete 7 table7 [(c7_113,c7_214),(c7_113,c7_244),(c7_113,c7_245),(c7_113,c7_266),(c7_113,c7_267),(c7_113,c7_268),(c7_113,c7_280),(c7_113,c7_281)] := complete_cert witness7_56_8 (by decide +kernel)
def witness7_56_16 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 27136,.bad 773],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.pressure 30208,.bad 773],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 30208,.bad 773],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 30208,.bad 773],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 30208,.bad 773]]
#time theorem proven7_56_16 : Complete 7 table7 [(c7_113,c7_282),(c7_113,c7_294),(c7_113,c7_295),(c7_113,c7_296),(c7_113,c7_297)] := complete_cert witness7_56_16 (by decide +kernel)
theorem segment7_56 : Complete 7 table7 seg7_56 := (complete_union proven7_56_0 (complete_union proven7_56_8 proven7_56_16))
end Disk
