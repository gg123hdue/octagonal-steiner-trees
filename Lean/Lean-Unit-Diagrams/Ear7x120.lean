import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_120_0 : List (List Action) := [[.pressure 33280,.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 34816,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 36352,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.bad 2560,.bad 2560,.bad 261,.bad 264,.pressure 25187,.bad 1536],[.pressure 149533581396992,.bad 261,.bad 264,.bad 1792,.bad 1792,.bad 1536],[.pressure 334251534874112,.bad 261,.bad 264,.bad 1792,.bad 1792,.bad 1536],[.pressure 334251534874112,.bad 261,.bad 264,.bad 1792,.bad 1792,.bad 1792],[.pressure 518969488351232,.bad 2306,.bad 2304,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_120_0 : Complete 7 table7 [(c7_240,c7_181),(c7_240,c7_220),(c7_240,c7_222),(c7_241,c7_0),(c7_241,c7_69),(c7_241,c7_217),(c7_241,c7_221),(c7_241,c7_286)] := complete_cert witness7_120_0 (by decide +kernel)
def witness7_120_8 : List (List Action) := [[.bad 773,.bad 261,.bad 2304,.bad 1792,.bad 1792,.pressure 42496],[.pressure 571746046487552,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 1536]]
#time theorem proven7_120_8 : Complete 7 table7 [(c7_241,c7_287),(c7_241,c7_299)] := complete_cert witness7_120_8 (by decide +kernel)
theorem segment7_120 : Complete 7 table7 seg7_120 := (complete_union proven7_120_0 proven7_120_8)
end Disk
