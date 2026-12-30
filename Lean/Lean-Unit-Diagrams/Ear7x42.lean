import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_42_0 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 8704,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744189440,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 123145302325760,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 19456,.bad 264,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 20992,.bad 1792,.bad 1536]]
#time theorem proven7_42_0 : Complete 7 table7 [(c7_84,c7_4),(c7_84,c7_14),(c7_84,c7_33),(c7_84,c7_60),(c7_84,c7_61),(c7_84,c7_63),(c7_84,c7_72),(c7_84,c7_112)] := complete_cert witness7_42_0 (by decide +kernel)
def witness7_42_8 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 255086697666560,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 281474976734720,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 307863255802880,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 466192930211840,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 518969488348160,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 5632,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 70368744186368,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 264,.bad 1792,.bad 1792]]
#time theorem proven7_42_8 : Complete 7 table7 [(c7_84,c7_117),(c7_84,c7_158),(c7_84,c7_162),(c7_84,c7_270),(c7_84,c7_284),(c7_85,c7_4),(c7_85,c7_14),(c7_85,c7_60)] := complete_cert witness7_42_8 (by decide +kernel)
def witness7_42_16 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.pressure 175921860466688,.bad 264,.bad 1792,.bad 1792],[.bad 1536,.bad 1536,.bad 1536,.pressure 16384,.bad 264,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 17920,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 255086697663488,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 281474976731648,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 307863255799808,.bad 1792,.bad 1536],[.bad 1536,.bad 1536,.bad 1536,.pressure 466192930208768,.bad 1792,.bad 1536]]
#time theorem proven7_42_16 : Complete 7 table7 [(c7_85,c7_61),(c7_85,c7_63),(c7_85,c7_72),(c7_85,c7_112),(c7_85,c7_117),(c7_85,c7_158),(c7_85,c7_162),(c7_85,c7_270)] := complete_cert witness7_42_16 (by decide +kernel)
def witness7_42_24 : List (List Action) := [[.bad 1536,.bad 1536,.bad 1536,.pressure 518969488345088,.bad 1792,.bad 1536]]
#time theorem proven7_42_24 : Complete 7 table7 [(c7_85,c7_284)] := complete_cert witness7_42_24 (by decide +kernel)
theorem segment7_42 : Complete 7 table7 seg7_42 := (complete_union (complete_union proven7_42_0 proven7_42_8) (complete_union proven7_42_16 proven7_42_24))
end Disk
