import Rows7
import Certificate
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
def witness7_40_0 : List (List Action) := [[.bad 2560,.bad 261,.bad 264,.bad 1792,.bad 1792,.give 99 917504 6553651],[.bad 2560,.pressure 10240,.bad 1792,.bad 1792,.bad 1792,.bad 1792],[.pressure 13312,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 13312,.bad 776,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 14848,.bad 776,.bad 1792,.bad 1792,.bad 1792,.bad 1792],[.pressure 16384,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 16384,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1536],[.pressure 17920,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1792]]
#time theorem proven7_40_0 : Complete 7 table7 [(c7_80,c7_0),(c7_80,c7_54),(c7_80,c7_89),(c7_80,c7_90),(c7_80,c7_91),(c7_80,c7_134),(c7_80,c7_135),(c7_80,c7_137)] := complete_cert witness7_40_0 (by decide +kernel)
def witness7_40_8 : List (List Action) := [[.pressure 20992,.bad 2304,.bad 1792,.bad 1792,.bad 1792,.bad 1792],[.pressure 27136,.bad 776,.bad 2304,.bad 1792,.bad 1792,.bad 1792],[.pressure 30208,.bad 773,.bad 1792,.bad 1792,.bad 1792,.bad 1792],[.pressure 33280,.bad 2306,.bad 1792,.bad 1792,.bad 1792,.bad 1792],[.pressure 518969488342016,.bad 2304,.bad 2304,.bad 1792,.bad 1792,.bad 2304],[.bad 1536,.bad 2560,.bad 261,.give 100 131072 131072,.bad 1536,.bad 1536],[.bad 1536,.bad 1536,.pressure 16896,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 2560,.give 160 131080 131072,.bad 1792,.bad 1536,.bad 1536]]
#time theorem proven7_40_8 : Complete 7 table7 [(c7_80,c7_181),(c7_80,c7_255),(c7_80,c7_271),(c7_80,c7_285),(c7_80,c7_287),(c7_81,c7_0),(c7_81,c7_10),(c7_81,c7_11)] := complete_cert witness7_40_8 (by decide +kernel)
def witness7_40_16 : List (List Action) := [[.bad 1536,.bad 1536,.pressure 19968,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 2560,.give 202 131072 131072,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.bad 261,.pressure 22786,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.bad 261,.pressure 22786,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.bad 261,.give 236 131072 131072,.bad 1536,.bad 1536],[.bad 1536,.bad 1536,.pressure 27648,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.pressure 27648,.bad 1792,.bad 1536,.bad 1536],[.bad 1536,.bad 261,.pressure 329,.bad 1792,.bad 1536,.bad 1536]]
#time theorem proven7_40_16 : Complete 7 table7 [(c7_81,c7_27),(c7_81,c7_28),(c7_81,c7_49),(c7_81,c7_50),(c7_81,c7_51),(c7_81,c7_108),(c7_81,c7_109),(c7_81,c7_154)] := complete_cert witness7_40_16 (by decide +kernel)
theorem segment7_40 : Complete 7 table7 seg7_40 := (complete_union proven7_40_0 (complete_union proven7_40_8 proven7_40_16))
end Disk
