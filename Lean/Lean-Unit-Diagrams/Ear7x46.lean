import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_46_0 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 11776,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 70368744190976,.bad 2304],[.bad 261,.bad 261,.pressure 13568,.bad 1536,.bad 2560,.bad 2560]]
#time theorem proven7_46_0 : Complete 7 table7 [(c7_92,c7_24),(c7_92,c7_25),(c7_93,c7_2)] := complete_cert witness7_46_0 (by decide +kernel)
theorem segment7_46 : Complete 7 table7 seg7_46 := proven7_46_0
end Disk
