import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_112_0 : List (List Action) := [[.bad 261,.bad 1792,.bad 1536,.bad 1536,.pressure 11776,.bad 261],[.bad 261,.bad 1792,.bad 1792,.bad 1536,.pressure 70368744190976,.bad 261],[.bad 2560,.pressure 23552,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 261,.pressure 25088,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 2560,.pressure 26624,.bad 1536,.bad 1536,.bad 1536,.bad 2560],[.bad 261,.pressure 32768,.bad 1536,.bad 1536,.bad 1536,.bad 261],[.bad 261,.pressure 35840,.bad 1536,.bad 1536,.bad 1536,.bad 261]]
#time theorem proven7_112_0 : Complete 7 table7 [(c7_224,c7_24),(c7_224,c7_25),(c7_225,c7_2),(c7_225,c7_9),(c7_225,c7_16),(c7_225,c7_64),(c7_225,c7_104)] := complete_cert witness7_112_0 (by decide +kernel)
theorem segment7_112 : Complete 7 table7 seg7_112 := proven7_112_0
end Disk
