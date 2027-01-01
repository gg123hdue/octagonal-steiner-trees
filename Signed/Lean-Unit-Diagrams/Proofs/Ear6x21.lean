import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_21_0 : List (List Action) := [[.bad 261,.pressure 4401,.bad 1536,.bad 2560,.bad 2560,.bad 2560],[.bad 261,.pressure 7485,.bad 1536,.bad 1536,.bad 261,.bad 261],[.bad 2304,.bad 2304,.pressure 123145302321152,.bad 261,.bad 261,.bad 261],[.bad 2304,.bad 1792,.pressure 175921860457472,.bad 261,.bad 261,.bad 2304],[.bad 2304,.bad 1792,.bad 1536,.pressure 10240,.bad 261,.bad 2304],[.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1792,.pressure 70368744186368]]
#time theorem proven6_21_0 : Complete 6 table6 [(c6_42,c6_2),(c6_42,c6_11),(c6_42,c6_29),(c6_42,c6_44),(c6_42,c6_45),(c6_43,c6_8)] := complete_cert witness6_21_0 (by decide +kernel)
theorem segment6_21 : Complete 6 table6 seg6_21 := proven6_21_0
end Disk
