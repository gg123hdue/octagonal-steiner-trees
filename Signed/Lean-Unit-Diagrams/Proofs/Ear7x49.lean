import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_49_0 : List (List Action) := [[.bad 2560,.pressure 13824,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.pressure 15104,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 2560,.pressure 15360,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 2560,.pressure 18432,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 261,.pressure 29184,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.pressure 32256,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 32256,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 32256,.bad 1536,.bad 1536,.bad 1536,.bad 261]]
#time theorem proven7_49_0 : Complete 7 table7 [(c7_98,c7_2),(c7_98,c7_5),(c7_98,c7_9),(c7_98,c7_23),(c7_98,c7_147),(c7_98,c7_170),(c7_98,c7_187),(c7_98,c7_189)] := complete_cert witness7_49_0 (by decide +kernel)
def witness7_49_8 : List (List Action) := [[.bad 2560,.pressure 14336,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.pressure 15104,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 2560,.pressure 15872,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 261,.pressure 29696,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.pressure 32256,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 32768,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 32768,.bad 1536,.bad 1536,.bad 1536,.bad 261]]
#time theorem proven7_49_8 : Complete 7 table7 [(c7_99,c7_2),(c7_99,c7_5),(c7_99,c7_9),(c7_99,c7_147),(c7_99,c7_170),(c7_99,c7_187),(c7_99,c7_189)] := complete_cert witness7_49_8 (by decide +kernel)
theorem segment7_49 : Complete 7 table7 seg7_49 := (complete_union proven7_49_0 proven7_49_8)
end Disk
