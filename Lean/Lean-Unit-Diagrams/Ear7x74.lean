import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_74_0 : List (List Action) := [[.bad 2560,.bad 2560,.bad 261,.bad 264,.give 162 917504 131072,.bad 1280],[.bad 2560,.bad 261,.bad 261,.bad 264,.pressure 377,.bad 1536],[.bad 2560,.bad 261,.bad 261,.bad 264,.pressure 377,.bad 1536],[.bad 2560,.bad 261,.bad 261,.bad 264,.pressure 377,.bad 1536],[.bad 2560,.bad 261,.bad 261,.bad 264,.give 284 917504 131072,.bad 1536],[.pressure 33280,.bad 264,.bad 2304,.bad 1792,.bad 1792,.bad 1538],[.bad 2560,.bad 2560,.bad 261,.bad 264,.pressure 17408,.bad 1536],[.bad 2560,.bad 261,.bad 261,.bad 264,.pressure 20480,.bad 1536]]
#time theorem proven7_74_0 : Complete 7 table7 [(c7_148,c7_0),(c7_148,c7_84),(c7_148,c7_85),(c7_148,c7_86),(c7_148,c7_88),(c7_148,c7_299),(c7_149,c7_0),(c7_149,c7_84)] := complete_cert witness7_74_0 (by decide +kernel)
def witness7_74_8 : List (List Action) := [[.bad 2560,.bad 261,.bad 261,.bad 264,.pressure 29696,.bad 1536],[.pressure 11776,.bad 773,.bad 264,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_74_8 : Complete 7 table7 [(c7_149,c7_88),(c7_149,c7_111)] := complete_cert witness7_74_8 (by decide +kernel)
theorem segment7_74 : Complete 7 table7 seg7_74 := (complete_union proven7_74_0 proven7_74_8)
end Disk
