import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_6_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 2560,.pressure 4608],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.bad 2560,.pressure 6144],[.bad 1536,.bad 1536,.bad 1536,.bad 1536,.pressure 8704,.bad 1536],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 123145302319616,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 149533581387776,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 149533581387776,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 175921860455936,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 202310139524096,.bad 2304]]
#time theorem proven7_6_0 : Complete 7 table7 [(c7_12,c7_1),(c7_12,c7_7),(c7_12,c7_13),(c7_13,c7_47),(c7_13,c7_79),(c7_13,c7_80),(c7_13,c7_82),(c7_13,c7_120)] := complete_cert witness7_6_0 (by decide +kernel)
def witness7_6_8 : List (List Action) := [[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 202310139524096,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 202310139524096,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 228698418592256,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 255086697660416,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 255086697660416,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 255086697660416,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 255086697660416,.bad 2304],[.bad 2304,.bad 2304,.bad 1792,.bad 1536,.pressure 281474976728576,.bad 2304]]
#time theorem proven7_6_8 : Complete 7 table7 [(c7_13,c7_121),(c7_13,c7_122),(c7_13,c7_124),(c7_13,c7_164),(c7_13,c7_167),(c7_13,c7_168),(c7_13,c7_169),(c7_13,c7_171)] := complete_cert witness7_6_8 (by decide +kernel)
def witness7_6_16 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 307863255796736,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 307863255796736,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 307863255796736,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 307863255796736,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 334251534864896,.bad 2304]]
#time theorem proven7_6_16 : Complete 7 table7 [(c7_13,c7_208),(c7_13,c7_210),(c7_13,c7_212),(c7_13,c7_213),(c7_13,c7_214)] := complete_cert witness7_6_16 (by decide +kernel)
theorem segment7_6 : Complete 7 table7 seg7_6 := (complete_union proven7_6_0 (complete_union proven7_6_8 proven7_6_16))
end Disk
