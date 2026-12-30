import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_100_0 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 96757023265280,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 123145302333440,.bad 2304]]
#time theorem proven7_100_0 : Complete 7 table7 [(c7_200,c7_46),(c7_200,c7_47)] := complete_cert witness7_100_0 (by decide +kernel)
theorem segment7_100 : Complete 7 table7 seg7_100 := proven7_100_0
end Disk
