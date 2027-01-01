import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_90_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 7168,.bad 261,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 16384,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 25600,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 214 131072 131072],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 245 917504 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 277,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 252 131080 131093,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 267 917504 131072]]
#time theorem proven7_90_0 : Complete 7 table7 [(c7_180,c7_31),(c7_180,c7_118),(c7_180,c7_250),(c7_181,c7_1),(c7_181,c7_7),(c7_181,c7_13),(c7_181,c7_14),(c7_181,c7_20)] := complete_cert witness7_90_0 (by decide +kernel)
def witness7_90_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 289,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 261,.give 281 917504 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 261,.give 295 917504 131072]]
#time theorem proven7_90_8 : Complete 7 table7 [(c7_181,c7_33),(c7_181,c7_41),(c7_181,c7_72)] := complete_cert witness7_90_8 (by decide +kernel)
theorem segment7_90 : Complete 7 table7 seg7_90 := (complete_union proven7_90_0 proven7_90_8)
end Disk
