import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_5_0 : List (List Action) := [[.bad 1792,.bad 1792,.pressure 123145302319616,.bad 2304,.bad 2304,.bad 1792],[.bad 1792,.bad 1792,.pressure 123145302319616,.bad 2304,.bad 2304,.bad 1792],[.bad 1792,.bad 1792,.pressure 175921860455936,.bad 2304,.bad 2304,.bad 1792],[.bad 1792,.bad 1792,.pressure 175921860455936,.bad 2304,.bad 2304,.bad 1792],[.bad 1792,.bad 1792,.pressure 175921860455936,.bad 2304,.bad 2304,.bad 1792],[.bad 1792,.bad 1792,.pressure 281474976728576,.bad 2304,.bad 2304,.bad 1792],[.bad 1792,.bad 1536,.pressure 360639813933056,.bad 2304,.bad 2304,.bad 1792],[.bad 2304,.bad 1538,.pressure 387028093001216,.bad 2306,.bad 2304,.bad 2304]]
#time theorem proven7_5_0 : Complete 7 table7 [(c7_10,c7_34),(c7_10,c7_35),(c7_10,c7_60),(c7_10,c7_61),(c7_10,c7_63),(c7_10,c7_160),(c7_10,c7_223),(c7_10,c7_225)] := complete_cert witness7_5_0 (by decide +kernel)
def witness7_5_8 : List (List Action) := [[.bad 1792,.bad 1792,.pressure 387028093001216,.bad 2304,.bad 2304,.bad 1792],[.bad 1792,.bad 1792,.pressure 492581209273856,.bad 2304,.bad 2304,.bad 1792],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 25 131080 131072],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 46 917512 131072],[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 66 131080 131093,.bad 1792],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 79 917512 131074],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 261,.give 120 917512 131074],[.bad 1536,.bad 1536,.bad 2560,.bad 2560,.bad 773,.give 164 917512 131074]]
#time theorem proven7_5_8 : Complete 7 table7 [(c7_10,c7_238),(c7_10,c7_275),(c7_11,c7_1),(c7_11,c7_7),(c7_11,c7_14),(c7_11,c7_20),(c7_11,c7_41),(c7_11,c7_72)] := complete_cert witness7_5_8 (by decide +kernel)
def witness7_5_16 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.bad 2560,.give 165 131080 393267,.bad 1538],[.bad 1536,.bad 1536,.bad 2560,.bad 261,.bad 773,.give 207 917512 131074],[.bad 1536,.bad 1536,.bad 2560,.bad 261,.bad 773,.give 239 917512 131074],[.bad 1536,.bad 1536,.bad 773,.bad 773,.bad 773,.give 261 917512 131074]]
#time theorem proven7_5_16 : Complete 7 table7 [(c7_11,c7_75),(c7_11,c7_113),(c7_11,c7_157),(c7_11,c7_199)] := complete_cert witness7_5_16 (by decide +kernel)
theorem segment7_5 : Complete 7 table7 seg7_5 := (complete_union proven7_5_0 (complete_union proven7_5_8 proven7_5_16))
end Disk
