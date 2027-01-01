import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_1_0 : List (List Action) := [[.bad 261,.bad 261,.give 3 131072 131072,.bad 1536,.bad 1536,.bad 1280],[.bad 1536,.give 9 393224 1835021,.bad 2304,.bad 1536,.bad 1536,.bad 1536],[.bad 1536,.give 10 131080 393231,.bad 1792,.bad 1536,.bad 1536,.bad 1536],[.bad 1536,.give 16 393224 393237,.bad 1792,.bad 1536,.bad 1536,.bad 1536],[.bad 1538,.bad 261,.give 24 917506 131074,.bad 1538,.bad 1536,.bad 1536],[.bad 1538,.pressure 801,.bad 2304,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.give 31 131080 393244,.bad 2304,.bad 1536,.bad 1536,.bad 1536],[.bad 1538,.pressure 811,.bad 1794,.bad 1538,.bad 1536,.bad 1536]]
#time theorem proven6_1_0 : Complete 6 table6 [(c6_2,c6_0),(c6_2,c6_5),(c6_2,c6_6),(c6_2,c6_8),(c6_2,c6_13),(c6_2,c6_22),(c6_2,c6_23),(c6_2,c6_35)] := complete_cert witness6_1_0 (by decide +kernel)
def witness6_1_8 : List (List Action) := [[.bad 1538,.pressure 12851,.bad 2304,.bad 1792,.bad 1536,.bad 1536],[.bad 261,.give 6 131072 786432,.bad 1280,.bad 1280,.bad 1280,.bad 2048],[.bad 261,.give 22 917506 2359298,.bad 1536,.bad 1536,.bad 261,.bad 261],[.bad 2304,.bad 2304,.pressure 4096,.bad 261,.bad 261,.bad 261],[.bad 2306,.bad 2306,.pressure 7168,.bad 261,.bad 261,.bad 261],[.bad 2306,.bad 1794,.pressure 10240,.bad 261,.bad 261,.bad 261]]
#time theorem proven6_1_8 : Complete 6 table6 [(c6_2,c6_40),(c6_3,c6_2),(c6_3,c6_11),(c6_3,c6_21),(c6_3,c6_29),(c6_3,c6_44)] := complete_cert witness6_1_8 (by decide +kernel)
theorem segment6_1 : Complete 6 table6 seg6_1 := (complete_union proven6_1_0 proven6_1_8)
end Disk
