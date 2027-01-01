import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_16_0 : List (List Action) := [[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 202310139524096,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 202310139524096,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 228698418592256,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 255086697660416,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 255086697660416,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 255086697660416,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 281474976728576,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 307863255796736,.bad 2304]]
#time theorem proven7_16_0 : Complete 7 table7 [(c7_32,c7_121),(c7_32,c7_122),(c7_32,c7_124),(c7_32,c7_167),(c7_32,c7_168),(c7_32,c7_169),(c7_32,c7_171),(c7_32,c7_208)] := complete_cert witness7_16_0 (by decide +kernel)
def witness7_16_8 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 307863255796736,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 307863255796736,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 307863255796736,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 334251534864896,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 360639813933056,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 360639813933056,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 360639813933056,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 360639813933056,.bad 2304]]
#time theorem proven7_16_8 : Complete 7 table7 [(c7_32,c7_210),(c7_32,c7_212),(c7_32,c7_213),(c7_32,c7_214),(c7_32,c7_242),(c7_32,c7_243),(c7_32,c7_244),(c7_32,c7_245)] := complete_cert witness7_16_8 (by decide +kernel)
def witness7_16_16 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 387028093001216,.bad 2304],[.bad 261,.give 70 131080 131072,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.give 111 131080 131072,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.give 155 917512 131074,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.give 218 131080 393216,.bad 1538,.bad 1536,.bad 1538,.bad 261]]
#time theorem proven7_16_16 : Complete 7 table7 [(c7_32,c7_246),(c7_33,c7_9),(c7_33,c7_23),(c7_33,c7_44),(c7_33,c7_103)] := complete_cert witness7_16_16 (by decide +kernel)
theorem segment7_16 : Complete 7 table7 seg7_16 := (complete_union proven7_16_0 (complete_union proven7_16_8 proven7_16_16))
end Disk
