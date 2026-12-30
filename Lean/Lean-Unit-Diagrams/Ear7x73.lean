import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_73_0 : List (List Action) := [[.bad 2560,.pressure 17408,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 2560,.pressure 18944,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 2560,.bad 2560,.bad 261,.bad 264,.give 161 131072 8912896,.bad 1280],[.pressure 202310139536384,.bad 261,.bad 264,.bad 1792,.bad 1792,.bad 1792],[.bad 261,.bad 261,.bad 261,.bad 264,.pressure 32133,.bad 1536],[.bad 261,.bad 261,.bad 261,.bad 264,.pressure 32133,.bad 1536],[.bad 261,.bad 261,.bad 261,.bad 264,.pressure 32770,.bad 1536],[.bad 261,.bad 261,.bad 261,.bad 264,.give 298 917504 16777216,.bad 1536]]
#time theorem proven7_73_0 : Complete 7 table7 [(c7_146,c7_2),(c7_146,c7_9),(c7_147,c7_0),(c7_147,c7_111),(c7_147,c7_125),(c7_147,c7_126),(c7_147,c7_127),(c7_147,c7_129)] := complete_cert witness7_73_0 (by decide +kernel)
theorem segment7_73 : Complete 7 table7 seg7_73 := proven7_73_0
end Disk
