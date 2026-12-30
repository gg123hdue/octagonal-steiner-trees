import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_8_0 : List (List Action) := [[.bad 261,.pressure 6144,.bad 1280,.bad 1280,.bad 1280,.bad 261],[.bad 2304,.bad 2304,.pressure 70368744186368,.bad 261,.bad 261,.bad 261],[.bad 261,.give 23 131072 3407897,.bad 1536,.bad 1536,.bad 261,.bad 261],[.bad 261,.give 40 917504 4980773,.bad 1536,.bad 1536,.bad 261,.bad 261]]
#time theorem proven6_8_0 : Complete 6 table6 [(c6_16,c6_2),(c6_16,c6_21),(c6_17,c6_2),(c6_17,c6_11)] := complete_cert witness6_8_0 (by decide +kernel)
theorem segment6_8 : Complete 6 table6 seg6_8 := proven6_8_0
end Disk
