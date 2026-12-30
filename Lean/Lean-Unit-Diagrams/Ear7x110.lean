import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_110_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 334251534864896,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 334251534864896,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 334251534864896,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 19456,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_110_0 : Complete 7 table7 [(c7_220,c7_143),(c7_220,c7_146),(c7_220,c7_183),(c7_220,c7_184),(c7_220,c7_186),(c7_221,c7_162)] := complete_cert witness7_110_0 (by decide +kernel)
theorem segment7_110 : Complete 7 table7 seg7_110 := proven7_110_0
end Disk
