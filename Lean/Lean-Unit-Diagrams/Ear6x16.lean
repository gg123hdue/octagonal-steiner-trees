import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_16_0 : List (List Action) := [[.bad 261,.pressure 9765,.bad 1536,.bad 1536,.bad 2560,.bad 2560],[.bad 2304,.bad 2304,.pressure 7168,.bad 261,.bad 261,.bad 261],[.bad 2304,.bad 1792,.pressure 10240,.bad 261,.bad 261,.bad 261],[.bad 2560,.bad 261,.bad 1792,.bad 1792,.pressure 9767,.bad 2560],[.bad 261,.bad 264,.bad 1792,.bad 1792,.bad 1792,.pressure 5632],[.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1792,.pressure 8704],[.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1792,.pressure 123145302321152]]
#time theorem proven6_16_0 : Complete 6 table6 [(c6_32,c6_2),(c6_32,c6_29),(c6_32,c6_44),(c6_33,c6_0),(c6_33,c6_6),(c6_33,c6_22),(c6_33,c6_23)] := complete_cert witness6_16_0 (by decide +kernel)
theorem segment6_16 : Complete 6 table6 seg6_16 := proven6_16_0
end Disk
