import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_89_0 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 281474976731648,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 334251534867968,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 334251534867968,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 228698418592256,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 281474976728576,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 334251534864896,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_89_0 : Complete 7 table7 [(c7_178,c7_143),(c7_178,c7_183),(c7_178,c7_184),(c7_179,c7_102),(c7_179,c7_142),(c7_179,c7_143),(c7_179,c7_146),(c7_179,c7_183)] := complete_cert witness7_89_0 (by decide +kernel)
def witness7_89_8 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 334251534864896,.bad 261,.bad 264,.bad 1792],[.bad 1536,.bad 1536,.pressure 334251534864896,.bad 261,.bad 264,.bad 1792]]
#time theorem proven7_89_8 : Complete 7 table7 [(c7_179,c7_184),(c7_179,c7_186)] := complete_cert witness7_89_8 (by decide +kernel)
theorem segment7_89 : Complete 7 table7 seg7_89 := (complete_union proven7_89_0 proven7_89_8)
end Disk
