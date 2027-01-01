import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_18_0 : List (List Action) := [[.bad 1536,.bad 2560,.bad 261,.give 43 131072 131072,.bad 1536,.bad 1536],[.bad 1536,.bad 2560,.bad 261,.give 74 131080 131072,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.bad 261,.give 115 917512 131072,.bad 1536,.bad 1536]]
#time theorem proven7_18_0 : Complete 7 table7 [(c7_36,c7_0),(c7_36,c7_6),(c7_36,c7_19)] := complete_cert witness7_18_0 (by decide +kernel)
theorem segment7_18 : Complete 7 table7 seg7_18 := proven7_18_0
end Disk
