import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_69_0 : List (List Action) := [[.bad 1792,.pressure 0,.bad 2560,.bad 261,.bad 261,.bad 1792],[.bad 1792,.pressure 7168,.bad 2560,.bad 261,.bad 261,.bad 1792],[.bad 1792,.pressure 22528,.bad 2560,.bad 261,.bad 261,.bad 264],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 17920,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 96757023262208,.bad 2304],[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 123145302330368,.bad 2304]]
#time theorem proven7_69_0 : Complete 7 table7 [(c7_138,c7_34),(c7_138,c7_35),(c7_138,c7_225),(c7_139,c7_45),(c7_139,c7_46),(c7_139,c7_47)] := complete_cert witness7_69_0 (by decide +kernel)
theorem segment7_69 : Complete 7 table7 seg7_69 := proven7_69_0
end Disk
