import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_37_0 : List (List Action) := [[.bad 2304,.bad 1792,.bad 1792,.bad 1536,.pressure 8704,.bad 261],[.bad 261,.give 136 131080 131074,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 261,.give 233 131080 131072,.bad 1536,.bad 1536,.bad 261,.bad 261],[.bad 261,.give 256 917512 131074,.bad 1536,.bad 1536,.bad 1536,.bad 261]]
#time theorem proven7_37_0 : Complete 7 table7 [(c7_74,c7_36),(c7_75,c7_9),(c7_75,c7_64),(c7_75,c7_104)] := complete_cert witness7_37_0 (by decide +kernel)
theorem segment7_37 : Complete 7 table7 seg7_37 := proven7_37_0
end Disk
