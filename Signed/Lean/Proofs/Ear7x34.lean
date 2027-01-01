import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_34_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 14848,.bad 264,.bad 1792,.bad 1792],[.bad 1792,.bad 1536,.pressure 123145302327296,.bad 261,.bad 264,.bad 1792],[.bad 1792,.bad 1536,.pressure 123145302327296,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 281474976736256,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 10240,.bad 261,.bad 1794,.bad 1792]]
#time theorem proven7_34_0 : Complete 7 table7 [(c7_68,c7_31),(c7_68,c7_34),(c7_68,c7_35),(c7_68,c7_160),(c7_69,c7_31)] := complete_cert witness7_34_0 (by decide +kernel)
theorem segment7_34 : Complete 7 table7 seg7_34 := proven7_34_0
end Disk
