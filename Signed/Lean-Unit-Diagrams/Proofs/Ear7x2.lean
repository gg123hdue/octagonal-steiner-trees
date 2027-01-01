import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_2_0 : List (List Action) := [[.bad 261,.give 38 917512 393218,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.give 130 917512 393218,.bad 1538,.bad 1536,.bad 1538,.bad 261],[.bad 1536,.bad 261,.bad 261,.give 8 131080 131072,.bad 1536,.bad 1280],[.bad 1536,.bad 261,.bad 264,.give 21 917512 131072,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.pressure 5890,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.give 31 131080 393237,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.pressure 8962,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.give 56 131080 393244,.bad 1792,.bad 1536,.bad 1536]]
#time theorem proven7_2_0 : Complete 7 table7 [(c7_4,c7_23),(c7_4,c7_104),(c7_5,c7_0),(c7_5,c7_6),(c7_5,c7_10),(c7_5,c7_11),(c7_5,c7_27),(c7_5,c7_28)] := complete_cert witness7_2_0 (by decide +kernel)
def witness7_2_8 : List (List Action) := [[.bad 1538,.bad 261,.bad 261,.pressure 12034,.bad 1538,.bad 1536],[.bad 1538,.bad 261,.bad 261,.pressure 12034,.bad 1538,.bad 1536],[.bad 1538,.bad 261,.bad 261,.give 92 917506 393218,.bad 1538,.bad 1536],[.bad 1536,.bad 773,.give 93 393224 393261,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.pressure 13570,.bad 1794,.bad 1538,.bad 1536],[.bad 1538,.bad 261,.bad 773,.pressure 15106,.bad 1538,.bad 1536],[.bad 1538,.bad 261,.bad 773,.pressure 15106,.bad 1538,.bad 1536],[.bad 1538,.bad 261,.bad 773,.pressure 15106,.bad 1538,.bad 1536]]
#time theorem proven7_2_8 : Complete 7 table7 [(c7_5,c7_49),(c7_5,c7_50),(c7_5,c7_51),(c7_5,c7_54),(c7_5,c7_68),(c7_5,c7_84),(c7_5,c7_85),(c7_5,c7_86)] := complete_cert witness7_2_8 (by decide +kernel)
def witness7_2_16 : List (List Action) := [[.bad 1538,.bad 261,.bad 773,.give 139 917506 393218,.bad 1538,.bad 1536],[.bad 1536,.bad 773,.give 140 393224 393273,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 1538,.pressure 16642,.bad 1794,.bad 1538,.bad 1536],[.bad 1536,.bad 261,.pressure 16642,.bad 1794,.bad 1538,.bad 1536],[.bad 1538,.bad 261,.bad 773,.pressure 18178,.bad 1538,.bad 1536],[.bad 1538,.bad 261,.bad 773,.pressure 18178,.bad 1538,.bad 1536],[.bad 1538,.bad 261,.bad 773,.pressure 18178,.bad 1538,.bad 1536],[.bad 1538,.bad 261,.bad 773,.give 182 917506 393218,.bad 1538,.bad 1536]]
#time theorem proven7_2_16 : Complete 7 table7 [(c7_5,c7_88),(c7_5,c7_91),(c7_5,c7_108),(c7_5,c7_109),(c7_5,c7_125),(c7_5,c7_126),(c7_5,c7_127),(c7_5,c7_129)] := complete_cert witness7_2_16 (by decide +kernel)
def witness7_2_24 : List (List Action) := [[.bad 1536,.bad 261,.pressure 19714,.bad 1794,.bad 1538,.bad 1536],[.bad 1536,.bad 261,.pressure 19714,.bad 1794,.bad 1538,.bad 1536],[.bad 1538,.bad 261,.bad 773,.pressure 21250,.bad 1538,.bad 1536],[.bad 1538,.bad 261,.bad 773,.pressure 21250,.bad 1538,.bad 1536],[.bad 1536,.bad 773,.pressure 22786,.bad 1794,.bad 1538,.bad 1536],[.bad 1536,.bad 773,.pressure 25858,.bad 1794,.bad 1538,.bad 1536]]
#time theorem proven7_2_24 : Complete 7 table7 [(c7_5,c7_153),(c7_5,c7_154),(c7_5,c7_173),(c7_5,c7_174),(c7_5,c7_197),(c7_5,c7_231)] := complete_cert witness7_2_24 (by decide +kernel)
theorem segment7_2 : Complete 7 table7 seg7_2 := (complete_union (complete_union proven7_2_0 proven7_2_8) (complete_union proven7_2_16 proven7_2_24))
end Disk
