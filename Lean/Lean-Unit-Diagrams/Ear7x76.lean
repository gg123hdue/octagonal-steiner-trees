import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_76_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 175921860469760,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860469760,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860469760,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302330368,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 123145302330368,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_76_0 : Complete 7 table7 [(c7_152,c7_60),(c7_152,c7_61),(c7_152,c7_63),(c7_153,c7_34),(c7_153,c7_35),(c7_153,c7_60),(c7_153,c7_61),(c7_153,c7_63)] := complete_cert witness7_76_0 (by decide +kernel)
def witness7_76_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 307863255805952,.bad 264,.bad 1536]]
#time theorem proven7_76_8 : Complete 7 table7 [(c7_153,c7_162)] := complete_cert witness7_76_8 (by decide +kernel)
theorem segment7_76 : Complete 7 table7 seg7_76 := (complete_union proven7_76_0 proven7_76_8)
end Disk
