import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_17_0 : List (List Action) := [[.bad 2560,.pressure 7680,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.pressure 9216,.bad 1536,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 261,.pressure 9216,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 10752,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.pressure 16384],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.pressure 16896],[.bad 261,.pressure 16896,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 18432,.bad 1536,.bad 1536,.bad 1536,.bad 261]]
#time theorem proven7_17_0 : Complete 7 table7 [(c7_34,c7_2),(c7_34,c7_5),(c7_34,c7_9),(c7_34,c7_16),(c7_34,c7_46),(c7_34,c7_47),(c7_34,c7_64),(c7_34,c7_77)] := complete_cert witness7_17_0 (by decide +kernel)
def witness7_17_8 : List (List Action) := [[.bad 261,.pressure 19968,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 19968,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 773,.pressure 23040,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 26112,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 773,.pressure 33280,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 2560,.pressure 8192,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.pressure 8960,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 261,.pressure 9728,.bad 1536,.bad 1536,.bad 1536,.bad 261]]
#time theorem proven7_17_8 : Complete 7 table7 [(c7_34,c7_103),(c7_34,c7_104),(c7_34,c7_148),(c7_34,c7_188),(c7_34,c7_251),(c7_35,c7_2),(c7_35,c7_5),(c7_35,c7_9)] := complete_cert witness7_17_8 (by decide +kernel)
def witness7_17_16 : List (List Action) := [[.bad 261,.pressure 11264,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.pressure 12800],[.bad 2304,.bad 1792,.bad 1536,.bad 1536,.bad 1536,.pressure 16640],[.bad 261,.pressure 17408,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 18944,.bad 1536,.bad 1536,.bad 1538,.bad 261],[.bad 261,.pressure 20480,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 20480,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 26624,.bad 1538,.bad 1536,.bad 1538,.bad 261]]
#time theorem proven7_17_16 : Complete 7 table7 [(c7_35,c7_16),(c7_35,c7_46),(c7_35,c7_47),(c7_35,c7_64),(c7_35,c7_77),(c7_35,c7_103),(c7_35,c7_104),(c7_35,c7_188)] := complete_cert witness7_17_16 (by decide +kernel)
def witness7_17_24 : List (List Action) := [[.bad 773,.pressure 33280,.bad 1536,.bad 1536,.bad 1538,.bad 261]]
#time theorem proven7_17_24 : Complete 7 table7 [(c7_35,c7_251)] := complete_cert witness7_17_24 (by decide +kernel)
theorem segment7_17 : Complete 7 table7 seg7_17 := (complete_union (complete_union proven7_17_0 proven7_17_8) (complete_union proven7_17_16 proven7_17_24))
end Disk
