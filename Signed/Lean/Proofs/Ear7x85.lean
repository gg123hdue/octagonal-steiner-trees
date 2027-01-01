import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_85_0 : List (List Action) := [[.bad 1536,.bad 2560,.bad 261,.give 185 131072 131072,.bad 1536,.bad 1536],[.bad 1536,.bad 1536,.pressure 28928,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 2560,.give 275 131080 131072,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 2560,.give 289 131072 131072,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.bad 261,.pressure 35072,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.bad 261,.pressure 35072,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.bad 261,.give 300 131072 131072,.bad 1536,.bad 1536],[.bad 1536,.bad 2560,.bad 261,.bad 264,.give 186 917504 9699403,.bad 1536]]
#time theorem proven7_85_0 : Complete 7 table7 [(c7_170,c7_0),(c7_170,c7_53),(c7_170,c7_54),(c7_170,c7_91),(c7_170,c7_125),(c7_170,c7_126),(c7_170,c7_129),(c7_171,c7_0)] := complete_cert witness7_85_0 (by decide +kernel)
theorem segment7_85 : Complete 7 table7 seg7_85 := proven7_85_0
end Disk
