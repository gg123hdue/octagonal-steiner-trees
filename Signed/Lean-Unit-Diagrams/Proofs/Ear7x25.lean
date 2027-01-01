import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_25_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 2560,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744183296,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 123145302327296,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302327296,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 10240,.bad 1800,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 11776,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 202310139524096,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 202310139531776,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_25_0 : Complete 7 table7 [(c7_50,c7_4),(c7_50,c7_14),(c7_50,c7_34),(c7_50,c7_35),(c7_50,c7_41),(c7_50,c7_71),(c7_50,c7_75),(c7_50,c7_76)] := complete_cert witness7_25_0 (by decide +kernel)
def witness7_25_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 228698418592256,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 255086697660416,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 360639813933056,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 387028093008896,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 413416372069376,.bad 1792,.bad 1536],[.give 81 917504 5767168,.bad 1280,.bad 2560,.bad 2560,.bad 261,.bad 264],[.bad 1536,.bad 1536,.pressure 0,.bad 261,.bad 264,.bad 1792],[.bad 1792,.pressure 16384,.bad 2560,.bad 261,.bad 261,.bad 1792]]
#time theorem proven7_25_8 : Complete 7 table7 [(c7_50,c7_114),(c7_50,c7_118),(c7_50,c7_224),(c7_50,c7_225),(c7_50,c7_250),(c7_51,c7_1),(c7_51,c7_8),(c7_51,c7_34)] := complete_cert witness7_25_8 (by decide +kernel)
def witness7_25_16 : List (List Action) := [[.bad 1792,.pressure 123145302327296,.bad 2560,.bad 261,.bad 261,.bad 1792],[.bad 1792,.pressure 202310139531776,.bad 2560,.bad 261,.bad 261,.bad 264],[.bad 1536,.bad 1536,.pressure 0,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 11776,.bad 261,.bad 264,.bad 1792],[.bad 1792,.pressure 387028093008896,.bad 2560,.bad 261,.bad 2304,.bad 264],[.bad 1536,.bad 1536,.pressure 20992,.bad 773,.bad 2304,.bad 1792]]
#time theorem proven7_25_16 : Complete 7 table7 [(c7_51,c7_35),(c7_51,c7_76),(c7_51,c7_92),(c7_51,c7_100),(c7_51,c7_225),(c7_51,c7_236)] := complete_cert witness7_25_16 (by decide +kernel)
theorem segment7_25 : Complete 7 table7 seg7_25 := (complete_union proven7_25_0 (complete_union proven7_25_8 proven7_25_16))
end Disk
