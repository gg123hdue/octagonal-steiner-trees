import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_10_0 : List (List Action) := [[.bad 2560,.bad 2304,.bad 1792,.bad 1792,.give 25 917504 3407899,.bad 2560],[.bad 261,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.pressure 10240],[.bad 2560,.bad 2560,.bad 264,.pressure 6656,.bad 1536,.bad 1536]]
#time theorem proven6_10_0 : Complete 6 table6 [(c6_20,c6_0),(c6_20,c6_40),(c6_21,c6_0)] := complete_cert witness6_10_0 (by decide +kernel)
theorem segment6_10 : Complete 6 table6 seg6_10 := proven6_10_0
end Disk
