import Rows6
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness6_24_0 : List (List Action) := [[.bad 2560,.bad 261,.bad 1792,.bad 1792,.pressure 9216,.bad 2560],[.bad 261,.bad 264,.bad 1792,.bad 1792,.bad 1792,.pressure 123145302325760],[.bad 773,.bad 1794,.bad 1792,.bad 1792,.bad 1792,.pressure 16384],[.bad 773,.bad 264,.bad 1792,.bad 1792,.bad 1792,.pressure 175921860462080],[.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1792,.pressure 123145302325760],[.bad 261,.bad 1792,.bad 1792,.bad 1792,.bad 1792,.pressure 16384]]
#time theorem proven6_24_0 : Complete 6 table6 [(c6_48,c6_0),(c6_48,c6_23),(c6_48,c6_30),(c6_48,c6_40),(c6_49,c6_23),(c6_49,c6_30)] := complete_cert witness6_24_0 (by decide +kernel)
theorem segment6_24 : Complete 6 table6 seg6_24 := proven6_24_0
end Disk
