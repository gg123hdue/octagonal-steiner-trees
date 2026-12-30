import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_62_0 : List (List Action) := [[.bad 1536,.bad 2560,.bad 261,.give 145 131080 131072,.give 146 917504 8126527,.bad 1536],[.bad 1536,.bad 2560,.give 274 131080 131129,.bad 1792,.bad 1792,.bad 1536],[.bad 1538,.bad 261,.bad 261,.pressure 18178,.bad 1538,.bad 2560],[.bad 1538,.bad 261,.bad 261,.pressure 18178,.bad 1538,.bad 2560],[.bad 1538,.bad 261,.bad 261,.give 288 917512 131074,.bad 1538,.bad 2560],[.bad 1536,.bad 1536,.bad 1536,.pressure 8704,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744189440,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 123145302325760,.bad 1792,.bad 1536]]
#time theorem proven7_62_0 : Complete 7 table7 [(c7_124,c7_0),(c7_124,c7_91),(c7_124,c7_126),(c7_124,c7_127),(c7_124,c7_129),(c7_125,c7_4),(c7_125,c7_14),(c7_125,c7_33)] := complete_cert witness7_62_0 (by decide +kernel)
def witness7_62_8 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 175921860469760,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418606080,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 22528,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 24064,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 307863255802880,.bad 1792,.bad 1536]]
#time theorem proven7_62_8 : Complete 7 table7 [(c7_125,c7_61),(c7_125,c7_97),(c7_125,c7_98),(c7_125,c7_99),(c7_125,c7_102),(c7_125,c7_113),(c7_125,c7_156),(c7_125,c7_161)] := complete_cert witness7_62_8 (by decide +kernel)
def witness7_62_16 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 334251534871040,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 360639813939200,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 571746046484480,.bad 1792,.bad 1536]]
#time theorem proven7_62_16 : Complete 7 table7 [(c7_125,c7_200),(c7_125,c7_205),(c7_125,c7_298)] := complete_cert witness7_62_16 (by decide +kernel)
theorem segment7_62 : Complete 7 table7 seg7_62 := (complete_union proven7_62_0 (complete_union proven7_62_8 proven7_62_16))
end Disk
