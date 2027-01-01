import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_68_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 171 131072 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 191 131080 131072,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 213 917504 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 277,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 226 131080 131093,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 244 917504 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 289,.bad 1536],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 266 917504 131072]]
#time theorem proven7_68_0 : Complete 7 table7 [(c7_137,c7_1),(c7_137,c7_4),(c7_137,c7_7),(c7_137,c7_13),(c7_137,c7_14),(c7_137,c7_20),(c7_137,c7_33),(c7_137,c7_41)] := complete_cert witness7_68_0 (by decide +kernel)
def witness7_68_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 261,.give 280 917504 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 261,.give 294 917504 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 38914,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 855,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.pressure 42077,.bad 1792]]
#time theorem proven7_68_8 : Complete 7 table7 [(c7_137,c7_72),(c7_137,c7_113),(c7_137,c7_198),(c7_137,c7_204),(c7_137,c7_235)] := complete_cert witness7_68_8 (by decide +kernel)
theorem segment7_68 : Complete 7 table7 seg7_68 := (complete_union proven7_68_0 proven7_68_8)
end Disk
