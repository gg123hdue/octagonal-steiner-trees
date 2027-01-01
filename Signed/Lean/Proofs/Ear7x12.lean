import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_12_0 : List (List Action) := [[.bad 2560,.bad 261,.bad 264,.bad 1792,.bad 1792,.give 34 131072 3145755],[.pressure 8704,.bad 264,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.bad 261,.bad 261,.bad 2304,.bad 1792,.bad 1792,.pressure 16384],[.bad 261,.bad 261,.bad 2304,.bad 1792,.bad 1792,.pressure 16384],[.bad 261,.bad 261,.bad 2304,.bad 1792,.bad 1792,.pressure 17410],[.pressure 11776,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 17920,.bad 2309,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.bad 1536,.bad 2560,.bad 261,.bad 264,.give 35 131072 3407899,.bad 1536]]
#time theorem proven7_12_0 : Complete 7 table7 [(c7_24,c7_0),(c7_24,c7_28),(c7_24,c7_49),(c7_24,c7_50),(c7_24,c7_51),(c7_24,c7_54),(c7_24,c7_154),(c7_25,c7_0)] := complete_cert witness7_12_0 (by decide +kernel)
def witness7_12_8 : List (List Action) := [[.bad 1538,.bad 261,.bad 261,.bad 2304,.pressure 16384,.bad 1536],[.bad 1538,.bad 261,.bad 261,.bad 2304,.pressure 16384,.bad 1536],[.bad 1538,.bad 261,.bad 261,.bad 2304,.pressure 17410,.bad 1536],[.bad 1536,.bad 261,.bad 773,.bad 2304,.pressure 19456,.bad 1536],[.bad 1536,.bad 261,.bad 773,.bad 2304,.pressure 19456,.bad 1536],[.bad 1536,.bad 261,.bad 773,.bad 2304,.pressure 19456,.bad 1536],[.bad 1536,.bad 261,.bad 773,.bad 2304,.pressure 20482,.bad 1536]]
#time theorem proven7_12_8 : Complete 7 table7 [(c7_25,c7_49),(c7_25,c7_50),(c7_25,c7_51),(c7_25,c7_84),(c7_25,c7_85),(c7_25,c7_86),(c7_25,c7_88)] := complete_cert witness7_12_8 (by decide +kernel)
theorem segment7_12 : Complete 7 table7 seg7_12 := (complete_union proven7_12_0 proven7_12_8)
end Disk
