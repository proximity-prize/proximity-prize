import ProximityPrize.SubmissionLower.MidLaunch
import ProximityPrize.SubmissionLower.FourthEquation
import ProximityPrize.SubmissionLower.FourthPrice
import ProximityPrize.SubmissionLower.FourthSurface
import ProximityPrize.SubmissionLower.HingePulse
set_option Elab.async false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def summitTry8 : Trial := ⟨2100,42,8,139,[]⟩
namespace PasssummitTry8
theorem projection_ok : checkProjection summitTry8 = true := by decide +kernel
def home : List (List Window) := [
  [⟨1,105,2096,4160,1343066143,1,1⟩,⟨106,209,4200,8320,3408356655,1,1⟩],
  [⟨2,209,4209,8320,2660860578,4,1⟩],
  [⟨2,209,165,8320,4044322001,4,1⟩],
  [⟨2,209,231,8320,4967289324,1,1⟩],
  [⟨3,209,297,8320,5911207462,1,4⟩],
  [⟨3,209,363,8320,6880599518,1,4⟩],
  [⟨3,209,429,8320,7879595027,1,4⟩],
  [⟨4,209,495,8320,8912002862,1,4⟩],
  [⟨4,209,561,8320,9981339103,1,5⟩],
  [⟨4,209,627,8320,11090840516,1,5⟩],
  [⟨5,107,693,4240,8373764398,1,1⟩,⟨108,209,4280,8320,17882578749,1,1⟩],
  [⟨5,107,759,4240,9127852910,1,1⟩,⟨108,209,4280,8320,19507171687,1,1⟩],
  [⟨5,107,825,4240,9900929824,1,1⟩,⟨108,209,4280,8320,23009938727,1,1⟩],
  [⟨6,209,891,8320,29303734609,1,1⟩],
  [⟨6,209,957,8320,31537751930,1,1⟩],
  [⟨6,209,1023,8320,33833567748,1,1⟩],
  [⟨7,209,1089,8320,36193672743,1,1⟩],
  [⟨7,209,1155,8320,38620383582,1,1⟩],
  [⟨7,209,1221,8320,41115849457,1,1⟩],
  [⟨8,209,1287,8320,43682059120,1,1⟩],
  [⟨8,209,1353,8320,46320848276,1,1⟩],
  [⟨8,209,1419,8320,49033907219,1,1⟩],
  [⟨9,209,1485,8320,51822788587,1,1⟩],
  [⟨9,209,1551,8320,54688915123,1,1⟩],
  [⟨9,209,1617,8320,57633587370,1,1⟩],
  [⟨10,209,1683,8320,60657991204,1,1⟩],
  [⟨10,209,1749,8320,63763205164,1,1⟩],
  [⟨10,209,1815,8320,71660261602,1,1⟩],
  [⟨11,209,1881,8320,75108011397,4,1⟩],
  [⟨11,209,1947,8320,78641485575,4,1⟩],
  [⟨11,209,2013,8320,82261487227,4,1⟩],
  [⟨12,209,2079,8320,85968740383,4,1⟩],
  [⟨12,209,2145,8320,89763895393,4,1⟩],
  [⟨12,209,2211,8320,93647534006,4,1⟩],
  [⟨13,209,2277,8320,97620174147,4,1⟩],
  [⟨13,209,2343,8320,101682274399,4,1⟩],
  [⟨13,209,2409,8320,105834238195,4,1⟩],
  [⟨14,209,2475,8320,110076417731,4,1⟩],
  [⟨14,209,2541,8320,114409117610,4,1⟩],
  [⟨14,209,2607,8320,118832598236,4,1⟩],
  [⟨15,209,2673,8320,123347078962,4,1⟩],
  [⟨15,209,2739,8320,127952741011,4,1⟩],
  [⟨15,209,2805,8320,132649730185,4,1⟩],
  [⟨16,209,2871,8320,137438159368,4,1⟩],
  [⟨16,209,2937,8320,142318110847,4,1⟩],
  [⟨16,209,3003,8320,147289638451,4,1⟩],
  [⟨17,209,3069,8320,152352769530,4,1⟩],
  [⟨17,209,3135,8320,157507506787,4,1⟩],
  [⟨17,209,3201,8320,167695793270,4,1⟩],
  [⟨18,209,3267,8320,173162764197,4,1⟩],
  [⟨18,209,3333,8320,178722968823,4,1⟩],
  [⟨18,209,3399,8320,184376338645,4,1⟩],
  [⟨19,209,3465,8320,190122786694,4,1⟩],
  [⟨19,209,3531,8320,195962208712,4,1⟩],
  [⟨19,209,3597,8320,201894484246,4,1⟩],
  [⟨20,209,3663,8320,207919477651,4,1⟩],
  [⟨20,209,3729,8320,214037039021,4,1⟩],
  [⟨20,209,3795,8320,220247005048,4,1⟩],
  [⟨21,209,3861,8320,226549199815,4,1⟩],
  [⟨21,209,3927,8320,232943435534,4,1⟩],
  [⟨21,209,3993,8320,239429513219,4,1⟩],
  [⟨22,209,4059,8320,246007223317,5,1⟩],
  [⟨22,209,4125,8320,252676346286,5,1⟩],
  [⟨22,209,4191,8320,259436653133,5,1⟩],
  [⟨23,209,4257,8320,266287905909,5,1⟩],
  [⟨23,209,4323,8320,273229858170,5,1⟩],
  [⟨23,209,4389,8320,280262255400,5,1⟩],
  [⟨24,209,4455,8320,287384835405,5,1⟩],
  [⟨24,209,4521,8320,294597328677,5,1⟩],
  [⟨24,209,4587,8320,301899458736,5,1⟩],
  [⟨25,209,4653,8320,309290942434,5,1⟩],
  [⟨25,209,4719,8320,316771490252,5,1⟩],
  [⟨25,209,4785,8320,324340806567,5,1⟩],
  [⟨26,209,4851,8320,331998589897,5,1⟩],
  [⟨26,209,4917,8320,339744533138,5,1⟩],
  [⟨26,209,4983,8320,347578323770,5,1⟩],
  [⟨27,209,5049,8320,355499644064,5,1⟩],
  [⟨27,209,5115,8320,363508171260,5,1⟩],
  [⟨27,209,5181,8320,371603577739,5,1⟩],
  [⟨28,209,5247,8320,379785531183,5,1⟩],
  [⟨28,209,5313,8320,388053694720,5,1⟩],
  [⟨28,209,5379,8320,396407727061,5,1⟩],
  [⟨29,209,5445,8320,408112832564,5,1⟩],
  [⟨29,209,5511,8320,416697527494,5,1⟩],
  [⟨29,209,5577,8320,425367602873,6,1⟩],
  [⟨30,209,5643,8320,434122699327,6,1⟩],
  [⟨30,209,5709,8320,442962453546,6,1⟩],
  [⟨30,209,5775,8320,451886498379,6,1⟩],
  [⟨31,209,5841,8320,460894462911,6,1⟩],
  [⟨31,209,5907,8320,469985972542,6,1⟩],
  [⟨31,209,5973,8320,479160649056,6,1⟩],
  [⟨32,209,6039,8320,488418110688,6,1⟩],
  [⟨32,209,6105,8320,497757972184,6,1⟩],
  [⟨32,209,6171,8320,507179844856,6,1⟩],
  [⟨33,209,6237,8320,516683336635,6,1⟩],
  [⟨33,209,6303,8320,526268052116,6,1⟩],
  [⟨33,209,6369,8320,470142766056,7,1⟩],
  [⟨34,209,6435,8320,478802365443,8,1⟩],
  [⟨34,209,6501,8320,487533344571,8,1⟩]
]
def far : List (List Window) := [
  [⟨1,104,0,0,0,0,0⟩],
  [⟨2,104,0,0,0,0,0⟩],
  [⟨2,104,0,0,0,0,0⟩],
  [⟨2,104,0,0,0,0,0⟩],
  [⟨3,104,0,0,0,0,0⟩],
  [⟨3,104,0,0,0,0,0⟩],
  [⟨3,104,0,0,0,0,0⟩],
  [⟨4,104,0,0,0,0,0⟩],
  [⟨4,104,0,0,0,0,0⟩],
  [⟨4,104,0,0,0,0,0⟩],
  [⟨5,104,0,0,0,0,0⟩],
  [⟨5,104,0,0,0,0,0⟩],
  [⟨5,104,0,0,0,0,0⟩],
  [⟨6,104,0,0,0,0,0⟩],
  [⟨6,104,0,0,0,0,0⟩],
  [⟨6,104,0,0,0,0,0⟩],
  [⟨7,104,0,0,0,0,0⟩],
  [⟨7,104,0,0,0,0,0⟩],
  [⟨7,104,0,0,0,0,0⟩],
  [⟨8,104,0,0,0,0,0⟩],
  [⟨8,104,0,0,0,0,0⟩],
  [⟨8,104,0,0,0,0,0⟩],
  [⟨9,104,0,0,0,0,0⟩],
  [⟨9,104,0,0,0,0,0⟩],
  [⟨9,104,0,0,0,0,0⟩],
  [⟨10,104,0,0,0,0,0⟩],
  [⟨10,104,0,0,0,0,0⟩],
  [⟨10,104,0,0,0,0,0⟩],
  [⟨11,104,0,0,0,0,0⟩],
  [⟨11,104,0,0,0,0,0⟩],
  [⟨11,104,0,0,0,0,0⟩],
  [⟨12,104,0,0,0,0,0⟩],
  [⟨12,104,0,0,0,0,0⟩],
  [⟨12,104,0,0,0,0,0⟩],
  [⟨13,104,0,0,0,0,0⟩],
  [⟨13,104,0,0,0,0,0⟩],
  [⟨13,104,2409,4120,42737934603,1,1⟩],
  [⟨14,104,2475,4120,44243338386,1,1⟩],
  [⟨14,104,2541,4120,45772724938,1,1⟩],
  [⟨14,104,2607,4120,47326125100,1,1⟩],
  [⟨15,104,2673,4120,48903552363,1,1⟩],
  [⟨15,104,2739,4120,50505003597,1,1⟩],
  [⟨15,104,2805,4120,52130459762,1,1⟩],
  [⟨16,104,2871,4120,53779886570,1,1⟩],
  [⟨16,104,2937,4120,55453235125,1,1⟩],
  [⟨16,104,3003,4120,57150442531,1,1⟩],
  [⟨17,104,3069,4120,58871432456,1,1⟩],
  [⟨17,104,3135,4120,60616115682,1,1⟩]
]
theorem coverage : scans summitTry8 home far = true := by decide +kernel
theorem valid : summitTry8.Checked := by
  have h := coverage
  let W := summitTry8
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)
end PasssummitTry8
def summitTry12 : Trial := ⟨2000,29,12,210,[]⟩
namespace PasssummitTry12
theorem projection_ok : checkProjection summitTry12 = true := by decide +kernel
def home : List (List Window) := [
  [⟨1,56,2200,2200,953740402,1,1⟩,⟨57,111,2240,4400,2419353643,1,1⟩,⟨112,222,4440,8840,3428671755,1,1⟩],
  [⟨2,222,4469,8840,2677636497,4,1⟩],
  [⟨2,222,165,8840,4071888691,4,1⟩],
  [⟨2,222,231,8840,5004639190,1,1⟩],
  [⟨3,222,297,8840,5960842171,1,1⟩],
  [⟨3,222,363,8840,6945483816,1,4⟩],
  [⟨3,222,429,8840,7963110635,1,4⟩],
  [⟨4,222,495,8840,9017900632,1,4⟩],
  [⟨4,222,561,8840,10113690992,1,4⟩],
  [⟨4,222,627,8840,11253992854,1,5⟩],
  [⟨5,222,4766,8840,10552964450,4,5⟩],
  [⟨5,113,759,4480,9210453365,1,1⟩,⟨114,222,4520,8840,19762377828,1,1⟩],
  [⟨5,113,825,4480,9999550283,1,1⟩,⟨114,222,4520,8840,23320998751,1,1⟩],
  [⟨6,222,891,8840,29730081106,1,1⟩],
  [⟨6,222,957,8840,32029991184,1,1⟩],
  [⟨6,222,1023,8840,34398187776,1,1⟩],
  [⟨7,222,1089,8840,36837334809,1,1⟩],
  [⟨7,222,1155,8840,39349897259,1,1⟩],
  [⟨7,222,1221,8840,41938149821,1,1⟩],
  [⟨8,222,1287,8840,44604186098,1,1⟩],
  [⟨8,222,1353,8840,47349928102,1,1⟩],
  [⟨8,222,1419,8840,50177135922,4,1⟩],
  [⟨9,222,1485,8840,53087417405,4,1⟩],
  [⟨9,222,1551,8840,56082237730,4,1⟩],
  [⟨9,222,1617,8840,59162928768,4,1⟩],
  [⟨10,222,1683,8840,62330698154,4,1⟩],
  [⟨10,222,1749,8840,65586638001,4,1⟩],
  [⟨10,222,1815,8840,73695397651,4,1⟩],
  [⟨11,222,1881,8840,77313351057,4,1⟩],
  [⟨11,222,1947,8840,81024710190,4,1⟩],
  [⟨11,222,2013,8840,84830275830,4,1⟩],
  [⟨12,222,2079,8840,88730765701,4,1⟩],
  [⟨12,222,2145,8840,92726820581,4,1⟩],
  [⟨12,222,2211,8840,96819010013,4,1⟩],
  [⟨13,222,2277,8840,101007837644,4,1⟩],
  [⟨13,222,2343,8840,105293746179,4,1⟩],
  [⟨13,222,2409,8840,109677121991,4,1⟩],
  [⟨14,222,2475,8840,114158299385,4,1⟩],
  [⟨14,222,2541,8840,118737564550,4,1⟩],
  [⟨14,222,2607,8840,123415159204,4,1⟩],
  [⟨15,222,2673,8840,128191283961,4,1⟩],
  [⟨15,222,2739,8840,133066101426,4,1⟩],
  [⟨15,222,2805,8840,138039739061,4,1⟩],
  [⟨16,222,2871,8840,143112291803,4,1⟩],
  [⟨16,222,2937,8840,148283824485,4,1⟩],
  [⟨16,222,3003,8840,153554374060,4,1⟩],
  [⟨17,222,3069,8840,158923951637,4,1⟩],
  [⟨17,222,3135,8840,164392544355,4,1⟩],
  [⟨17,222,3201,8840,175019524094,4,1⟩],
  [⟨18,222,3267,8840,180821385274,5,1⟩],
  [⟨18,222,3333,8840,186724029144,5,1⟩],
  [⟨18,222,3399,8840,192727374089,5,1⟩],
  [⟨19,222,3465,8840,198831320782,5,1⟩],
  [⟨19,222,3531,8840,205035753365,5,1⟩],
  [⟨19,222,3597,8840,211340540537,5,1⟩],
  [⟨20,222,3663,8840,217745536558,5,1⟩],
  [⟨20,222,3729,8840,224250582166,5,1⟩],
  [⟨20,222,3795,8840,230855505434,5,1⟩],
  [⟨21,222,3861,8840,237560122542,5,1⟩],
  [⟨21,222,3927,8840,244364238503,5,1⟩],
  [⟨21,222,3993,8840,251267647827,5,1⟩],
  [⟨22,222,4059,8840,258270135125,5,1⟩],
  [⟨22,222,4125,8840,265371475680,5,1⟩],
  [⟨22,222,4191,8840,272571435963,5,1⟩],
  [⟨23,222,4257,8840,279869774113,5,1⟩],
  [⟨23,222,4323,8840,287266240380,5,1⟩],
  [⟨23,222,4389,8840,294760577529,5,1⟩],
  [⟨24,222,4455,8840,302352521225,6,1⟩],
  [⟨24,222,4521,8840,310041800371,6,1⟩],
  [⟨24,222,4587,8840,317828137441,6,1⟩],
  [⟨25,222,4653,8840,325711248766,6,1⟩],
  [⟨25,222,4719,8840,333690844817,6,1⟩],
  [⟨25,222,4785,8840,341766630455,6,1⟩],
  [⟨26,222,4851,8840,349938305171,6,1⟩],
  [⟨26,222,4917,8840,358205563294,6,1⟩],
  [⟨26,222,4983,8840,366568094204,6,1⟩],
  [⟨27,222,5049,8840,375025582511,6,1⟩],
  [⟨27,222,5115,8840,383577708227,6,1⟩],
  [⟨27,222,5181,8840,392224146932,6,1⟩],
  [⟨28,222,5247,8840,400964569916,6,1⟩],
  [⟨28,222,5313,8840,409798644319,7,1⟩],
  [⟨28,222,5379,8840,418726033258,7,1⟩],
  [⟨29,222,5445,8840,431145844322,7,1⟩],
  [⟨29,222,5511,8840,440322613048,7,1⟩],
  [⟨29,222,5577,8840,449592276412,7,1⟩],
  [⟨30,222,5643,8840,458954480898,7,1⟩],
  [⟨30,222,5709,8840,468408869412,7,1⟩],
  [⟨30,222,5775,8840,477955081372,7,1⟩],
  [⟨31,222,5841,8840,487592752779,7,1⟩],
  [⟨31,222,5907,8840,497321516289,8,1⟩],
  [⟨31,222,5973,8840,507141001281,8,1⟩],
  [⟨32,222,6039,8840,517050833915,8,1⟩],
  [⟨32,222,6105,8840,527050637188,8,1⟩],
  [⟨32,222,6171,8840,537140030987,8,1⟩],
  [⟨33,222,6237,8840,547318632134,8,1⟩]
]
def far : List (List Window) := [
  [⟨1,111,0,0,0,0,0⟩],
  [⟨2,111,0,0,0,0,0⟩],
  [⟨2,111,0,0,0,0,0⟩],
  [⟨2,111,0,0,0,0,0⟩],
  [⟨3,111,0,0,0,0,0⟩],
  [⟨3,111,0,0,0,0,0⟩],
  [⟨3,111,0,0,0,0,0⟩],
  [⟨4,111,0,0,0,0,0⟩],
  [⟨4,111,0,0,0,0,0⟩],
  [⟨4,111,0,0,0,0,0⟩],
  [⟨5,111,0,0,0,0,0⟩],
  [⟨5,111,0,0,0,0,0⟩],
  [⟨5,111,0,0,0,0,0⟩],
  [⟨6,111,0,0,0,0,0⟩],
  [⟨6,111,0,0,0,0,0⟩],
  [⟨6,111,0,0,0,0,0⟩],
  [⟨7,111,0,0,0,0,0⟩],
  [⟨7,111,0,0,0,0,0⟩],
  [⟨7,111,0,0,0,0,0⟩],
  [⟨8,111,0,0,0,0,0⟩],
  [⟨8,111,0,0,0,0,0⟩],
  [⟨8,111,0,0,0,0,0⟩],
  [⟨9,111,0,0,0,0,0⟩],
  [⟨9,111,0,0,0,0,0⟩],
  [⟨9,111,0,0,0,0,0⟩],
  [⟨10,111,0,0,0,0,0⟩],
  [⟨10,111,0,0,0,0,0⟩],
  [⟨10,111,0,0,0,0,0⟩],
  [⟨11,111,0,0,0,0,0⟩],
  [⟨11,111,0,0,0,0,0⟩],
  [⟨11,111,0,0,0,0,0⟩],
  [⟨12,111,0,0,0,0,0⟩],
  [⟨12,111,0,0,0,0,0⟩],
  [⟨12,111,2211,4400,39419540671,1,1⟩],
  [⟨13,111,2277,4400,40923571818,1,1⟩],
  [⟨13,111,2343,4400,42454089994,1,1⟩],
  [⟨13,111,2409,4400,44011194818,1,1⟩],
  [⟨14,111,2475,4400,45594964931,1,1⟩],
  [⟨14,111,2541,4400,47205458978,1,1⟩],
  [⟨14,111,2607,4400,48842716545,1,1⟩],
  [⟨15,111,2673,4400,50506759057,1,1⟩],
  [⟨15,111,2739,4400,52197590625,1,1⟩],
  [⟨15,111,2805,4400,53915198858,1,1⟩],
  [⟨16,111,2871,4400,55659555629,1,1⟩],
  [⟨16,111,2937,4400,57430617802,1,1⟩],
  [⟨16,111,3003,4400,59228327914,1,1⟩]
]
theorem coverage : scans summitTry12 home far = true := by decide +kernel
theorem valid : summitTry12.Checked := by
  have h := coverage
  let W := summitTry12
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)
end PasssummitTry12
def summitTry14 : Trial := ⟨2000,17,14,186,[]⟩
namespace PasssummitTry14
theorem projection_ok : checkProjection summitTry14 = true := by decide +kernel
def home : List (List Window) := [
  [⟨1,115,2296,4560,1372243373,1,1⟩,⟨116,229,4600,9120,3482559079,1,1⟩,⟨230,234,9160,9320,3520547094,1,1⟩],
  [⟨2,234,4709,9320,2749849536,4,1⟩],
  [⟨2,234,165,9320,4182780515,4,1⟩],
  [⟨2,234,231,9320,5142773758,4,1⟩],
  [⟨3,234,297,9320,6128117103,1,1⟩],
  [⟨3,234,363,9320,7144164400,1,4⟩],
  [⟨3,234,429,9320,8195793775,1,4⟩],
  [⟨4,234,495,9320,9287479558,1,4⟩],
  [⟨4,234,561,9320,10423320653,1,4⟩],
  [⟨4,234,627,9320,11607056539,1,4⟩],
  [⟨5,234,693,9320,12842081356,1,5⟩],
  [⟨5,234,759,9320,14131459449,4,5⟩],
  [⟨5,234,825,9320,15477943150,4,5⟩],
  [⟨6,234,891,9320,16883992529,4,6⟩],
  [⟨6,234,5138,9320,15565487936,4,6⟩],
  [⟨6,234,5171,9320,16864462238,4,6⟩],
  [⟨7,234,1089,9320,21480197815,4,7⟩],
  [⟨7,234,1155,9320,23144011792,4,7⟩],
  [⟨7,234,1221,9320,24876054847,4,7⟩],
  [⟨8,234,1287,9320,26677478148,4,7⟩],
  [⟨8,234,1353,9320,28549283143,4,8⟩],
  [⟨8,234,1419,9320,30492337769,4,8⟩],
  [⟨9,234,1485,9320,32507391204,4,8⟩],
  [⟨9,234,1551,9320,34595087193,4,8⟩],
  [⟨9,234,1617,9320,36755976001,4,8⟩],
  [⟨10,234,1683,9320,38990525095,4,8⟩],
  [⟨10,234,1749,9320,41299128641,5,8⟩],
  [⟨10,234,1815,9320,43682115931,5,8⟩],
  [⟨11,234,1881,9320,46139758830,5,8⟩],
  [⟨11,234,1947,9320,48672278353,5,8⟩],
  [⟨11,234,9320,9320,43494155739,5,8⟩],
  [⟨12,234,9320,9320,45769599415,5,8⟩],
  [⟨12,234,9320,9320,48108901255,5,8⟩],
  [⟨12,234,9320,9320,50512119806,5,8⟩],
  [⟨13,234,9320,9320,52979289825,5,8⟩],
  [⟨13,234,9320,9320,55510424877,6,8⟩],
  [⟨13,234,9320,9320,58105519603,6,8⟩],
  [⟨14,234,9320,9320,60764551733,6,8⟩],
  [⟨14,234,9320,9320,63487483847,6,8⟩],
  [⟨14,234,9320,9320,66274264934,6,7⟩],
  [⟨15,234,9320,9320,69124831760,6,7⟩],
  [⟨15,234,9320,9320,72039110082,6,7⟩],
  [⟨15,234,9320,9320,75017015715,6,7⟩],
  [⟨16,234,9320,9320,78058455483,6,7⟩],
  [⟨16,234,9320,9320,81163328051,6,7⟩],
  [⟨16,234,9320,9320,84331524673,6,7⟩],
  [⟨17,234,9320,9320,87562929843,6,7⟩],
  [⟨17,234,9320,9320,90857421888,6,7⟩],
  [⟨17,234,9320,9320,94214873484,6,7⟩],
  [⟨18,234,9320,9320,97635152118,6,7⟩],
  [⟨18,234,9320,9320,101118120501,6,7⟩],
  [⟨18,234,9320,9320,104663636941,6,7⟩],
  [⟨19,234,9320,9320,108271555661,6,7⟩],
  [⟨19,234,9320,9320,111941727105,6,7⟩],
  [⟨19,234,9320,9320,115673998190,6,7⟩],
  [⟨20,234,9320,9320,119468212551,6,7⟩],
  [⟨20,234,9320,9320,123324210745,6,7⟩],
  [⟨20,234,9320,9320,127241830443,6,7⟩],
  [⟨21,234,9320,9320,131220906602,6,7⟩],
  [⟨21,234,9320,9320,135261271617,7,7⟩],
  [⟨21,234,9320,9320,139362755457,7,7⟩],
  [⟨22,234,9320,9320,143525185791,7,7⟩],
  [⟨22,234,9320,9320,147748388102,7,7⟩],
  [⟨22,234,9320,9320,152032185784,7,7⟩],
  [⟨23,234,9320,9320,156376400234,7,7⟩],
  [⟨23,234,9320,9320,160780850937,7,7⟩],
  [⟨23,234,9320,9320,165245355537,7,7⟩],
  [⟨24,234,9320,9320,169769729908,7,7⟩],
  [⟨24,234,9320,9320,174353788211,7,7⟩],
  [⟨24,234,9320,9320,178997342952,8,7⟩],
  [⟨25,234,9320,9320,183700205028,8,7⟩],
  [⟨25,234,9320,9320,188462183779,8,8⟩],
  [⟨25,234,9320,9320,193283087020,8,8⟩],
  [⟨26,234,9320,9320,198162721085,8,8⟩],
  [⟨26,234,9320,9320,203100890859,8,8⟩],
  [⟨26,234,9320,9320,208097399803,9,8⟩],
  [⟨27,234,9320,9320,213152049991,9,8⟩],
  [⟨27,234,9320,9320,218264642124,9,8⟩],
  [⟨27,234,9320,9320,223434975560,9,8⟩],
  [⟨28,234,9320,9320,228662848331,9,8⟩],
  [⟨28,234,9320,9320,233948057163,10,8⟩],
  [⟨28,234,9320,9320,239290397488,10,8⟩],
  [⟨29,234,9320,9320,244689663465,11,8⟩],
  [⟨29,234,9320,9320,250145647986,11,8⟩],
  [⟨29,234,9320,9320,255658142694,12,8⟩],
  [⟨30,234,9320,9320,261226937990,12,9⟩],
  [⟨30,234,9320,9320,266851823041,13,9⟩],
  [⟨30,234,9320,9320,272532585792,14,9⟩],
  [⟨31,234,9320,9320,278269012970,14,9⟩],
  [⟨31,234,9320,9320,284060890092,16,9⟩],
  [⟨31,234,9320,9320,289908001468,17,9⟩],
  [⟨32,234,9320,9320,295810130208,19,9⟩],
  [⟨32,234,9320,9320,301767058224,23,10⟩]
]
def far : List (List Window) := [
  [⟨1,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨2,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨3,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨4,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨5,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨6,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨7,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨8,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨9,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨10,117,0,0,0,0,0⟩],
  [⟨11,117,0,0,0,0,0⟩],
  [⟨11,117,0,0,0,0,0⟩],
  [⟨11,117,0,0,0,0,0⟩],
  [⟨12,117,0,0,0,0,0⟩],
  [⟨12,117,2145,4640,39311923275,1,1⟩],
  [⟨12,117,2211,4640,40858936069,1,1⟩],
  [⟨13,117,2277,4640,42434421761,1,1⟩],
  [⟨13,117,2343,4640,44038517900,1,1⟩],
  [⟨13,117,2409,4640,45671338966,1,1⟩],
  [⟨14,117,2475,4640,47332977493,1,1⟩],
  [⟨14,117,2541,4640,49023505153,1,1⟩],
  [⟨14,117,2607,4640,50742973785,1,1⟩],
  [⟨15,117,2673,4640,52491416369,1,1⟩],
  [⟨15,117,2739,4640,54268847965,1,1⟩],
  [⟨15,117,2805,4640,56075266588,1,1⟩],
  [⟨16,117,2871,4640,57910654044,1,1⟩],
  [⟨16,117,2937,4640,59774976720,1,1⟩]
]
theorem coverage : scans summitTry14 home far = true := by decide +kernel
theorem valid : summitTry14.Checked := by
  have h := coverage
  let W := summitTry14
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)
end PasssummitTry14
def summitTry10 : Trial := ⟨2100,37,10,187,[]⟩
namespace PasssummitTry10
theorem projection_ok : checkProjection summitTry10 = true := by decide +kernel
def home : List (List Window) := [
  [⟨1,54,2120,2120,959402225,1,1⟩,⟨55,107,2160,4240,2433634821,1,1⟩,⟨108,214,4280,8520,3449080424,1,1⟩],
  [⟨2,214,4309,8520,2692825856,4,1⟩],
  [⟨2,214,165,8520,4093318085,4,1⟩],
  [⟨2,214,231,8520,5028176271,1,1⟩],
  [⟨3,214,297,8520,5984730020,1,1⟩],
  [⟨3,214,363,8520,6967650197,1,4⟩],
  [⟨3,214,429,8520,7981200795,1,4⟩],
  [⟨4,214,495,8520,9029312185,1,4⟩],
  [⟨4,214,561,8520,10115609153,1,4⟩],
  [⟨4,214,627,8520,11243424698,1,5⟩],
  [⟨5,214,693,8520,12415810279,1,5⟩],
  [⟨5,214,4639,8520,11565294567,4,5⟩],
  [⟨5,109,825,4320,10004989465,1,1⟩,⟨110,214,4360,8520,23320498260,1,1⟩],
  [⟨6,214,891,8520,29705611608,1,1⟩],
  [⟨6,214,957,8520,31977333185,1,1⟩],
  [⟨6,214,1023,8520,34312907949,1,1⟩],
  [⟨7,214,1089,8520,36714895089,1,1⟩],
  [⟨7,214,1155,8520,39185672724,1,1⟩],
  [⟨7,214,1221,8520,41727444919,1,1⟩],
  [⟨8,214,1287,8520,44342249215,1,1⟩],
  [⟨8,214,1353,8520,47031964517,1,1⟩],
  [⟨8,214,1419,8520,49798319225,1,1⟩],
  [⟨9,214,1485,8520,52642899448,1,1⟩],
  [⟨9,214,1551,8520,55567157234,1,1⟩],
  [⟨9,214,1617,8520,58572418676,1,1⟩],
  [⟨10,214,1683,8520,61659891858,4,1⟩],
  [⟨10,214,1749,8520,64830674544,4,1⟩],
  [⟨10,214,1815,8520,72856928573,4,1⟩],
  [⟨11,214,1881,8520,76378172297,4,1⟩],
  [⟨11,214,1947,8520,79987775906,4,1⟩],
  [⟨11,214,2013,8520,83686555363,4,1⟩],
  [⟨12,214,2079,8520,87475245800,4,1⟩],
  [⟨12,214,2145,8520,91354507113,4,1⟩],
  [⟨12,214,2211,8520,95324929242,4,1⟩],
  [⟨13,214,2277,8520,99387037121,4,1⟩],
  [⟨13,214,2343,8520,103541295314,4,1⟩],
  [⟨13,214,2409,8520,107788112350,4,1⟩],
  [⟨14,214,2475,8520,112127844758,4,1⟩],
  [⟨14,214,2541,8520,116560800822,4,1⟩],
  [⟨14,214,2607,8520,121087244070,4,1⟩],
  [⟨15,214,2673,8520,125707396508,4,1⟩],
  [⟨15,214,2739,8520,130421441620,4,1⟩],
  [⟨15,214,2805,8520,135229527135,4,1⟩],
  [⟨16,214,2871,8520,140131767598,4,1⟩],
  [⟨16,214,2937,8520,145128246730,4,1⟩],
  [⟨16,214,3003,8520,150219019621,4,1⟩],
  [⟨17,214,3069,8520,155404114745,4,1⟩],
  [⟨17,214,3135,8520,160683535818,4,1⟩],
  [⟨17,214,3201,8520,171076619250,4,1⟩],
  [⟨18,214,3267,8520,176676454193,4,1⟩],
  [⟨18,214,3333,8520,182372306444,4,1⟩],
  [⟨18,214,3399,8520,188164108476,4,1⟩],
  [⟨19,214,3465,8520,194051774289,4,1⟩],
  [⟨19,214,3531,8520,200035200598,4,1⟩],
  [⟨19,214,3597,8520,206114267939,4,1⟩],
  [⟨20,214,3663,8520,212288841690,4,1⟩],
  [⟨20,214,3729,8520,218558773005,5,1⟩],
  [⟨20,214,3795,8520,224923899687,5,1⟩],
  [⟨21,214,3861,8520,231384046987,5,1⟩],
  [⟨21,214,3927,8520,237939028345,5,1⟩],
  [⟨21,214,3993,8520,244588646072,5,1⟩],
  [⟨22,214,4059,8520,251332691985,5,1⟩],
  [⟨22,214,4125,8520,258170947988,5,1⟩],
  [⟨22,214,4191,8520,265103186615,5,1⟩],
  [⟨23,214,4257,8520,272129171523,5,1⟩],
  [⟨23,214,4323,8520,279248657959,5,1⟩],
  [⟨23,214,4389,8520,286461393186,5,1⟩],
  [⟨24,214,4455,8520,293767116875,5,1⟩],
  [⟨24,214,4521,8520,301165561474,5,1⟩],
  [⟨24,214,4587,8520,308656452545,5,1⟩],
  [⟨25,214,4653,8520,316239509075,5,1⟩],
  [⟨25,214,4719,8520,323914443771,5,1⟩],
  [⟨25,214,4785,8520,331680963326,5,1⟩],
  [⟨26,214,4851,8520,339538768668,5,1⟩],
  [⟨26,214,4917,8520,347487555192,5,1⟩],
  [⟨26,214,4983,8520,355527012975,5,1⟩],
  [⟨27,214,5049,8520,363656826971,6,1⟩],
  [⟨27,214,5115,8520,371876677198,6,1⟩],
  [⟨27,214,5181,8520,380186238909,6,1⟩],
  [⟨28,214,5247,8520,388585182749,6,1⟩],
  [⟨28,214,5313,8520,397073174900,6,1⟩],
  [⟨28,214,5379,8520,405649877223,6,1⟩],
  [⟨29,214,5445,8520,417644860138,6,1⟩],
  [⟨29,214,5511,8520,426459435752,6,1⟩],
  [⟨29,214,5577,8520,435362262824,6,1⟩],
  [⟨30,214,5643,8520,444352985512,6,1⟩],
  [⟨30,214,5709,8520,453431244134,6,1⟩],
  [⟨30,214,5775,8520,462596675258,6,1⟩],
  [⟨31,214,5841,8520,471848911780,6,1⟩],
  [⟨31,214,5907,8520,481187583009,6,1⟩],
  [⟨31,214,5973,8520,490612314729,6,1⟩],
  [⟨32,214,6039,8520,500122729268,7,1⟩],
  [⟨32,214,6105,8520,509718445561,7,1⟩],
  [⟨32,214,6171,8520,519399079204,7,1⟩],
  [⟨33,214,6237,8520,529164242504,7,1⟩],
  [⟨33,214,6303,8520,539013544530,7,1⟩],
  [⟨33,214,6369,8520,481745795759,9,5⟩]
]
def far : List (List Window) := [
  [⟨1,107,0,0,0,0,0⟩],
  [⟨2,107,0,0,0,0,0⟩],
  [⟨2,107,0,0,0,0,0⟩],
  [⟨2,107,0,0,0,0,0⟩],
  [⟨3,107,0,0,0,0,0⟩],
  [⟨3,107,0,0,0,0,0⟩],
  [⟨3,107,0,0,0,0,0⟩],
  [⟨4,107,0,0,0,0,0⟩],
  [⟨4,107,0,0,0,0,0⟩],
  [⟨4,107,0,0,0,0,0⟩],
  [⟨5,107,0,0,0,0,0⟩],
  [⟨5,107,0,0,0,0,0⟩],
  [⟨5,107,0,0,0,0,0⟩],
  [⟨6,107,0,0,0,0,0⟩],
  [⟨6,107,0,0,0,0,0⟩],
  [⟨6,107,0,0,0,0,0⟩],
  [⟨7,107,0,0,0,0,0⟩],
  [⟨7,107,0,0,0,0,0⟩],
  [⟨7,107,0,0,0,0,0⟩],
  [⟨8,107,0,0,0,0,0⟩],
  [⟨8,107,0,0,0,0,0⟩],
  [⟨8,107,0,0,0,0,0⟩],
  [⟨9,107,0,0,0,0,0⟩],
  [⟨9,107,0,0,0,0,0⟩],
  [⟨9,107,0,0,0,0,0⟩],
  [⟨10,107,0,0,0,0,0⟩],
  [⟨10,107,0,0,0,0,0⟩],
  [⟨10,107,0,0,0,0,0⟩],
  [⟨11,107,0,0,0,0,0⟩],
  [⟨11,107,0,0,0,0,0⟩],
  [⟨11,107,0,0,0,0,0⟩],
  [⟨12,107,0,0,0,0,0⟩],
  [⟨12,107,0,0,0,0,0⟩],
  [⟨12,107,0,0,0,0,0⟩],
  [⟨13,107,0,0,0,0,0⟩],
  [⟨13,107,2343,4240,42060197225,1,1⟩],
  [⟨13,107,2409,4240,43579276231,1,1⟩],
  [⟨14,107,2475,4240,45123348082,1,1⟩],
  [⟨14,107,2541,4240,46692469508,1,1⟩],
  [⟨14,107,2607,4240,48286678710,1,1⟩],
  [⟨15,107,2673,4240,49905996168,1,1⟩],
  [⟨15,107,2739,4240,51550425420,1,1⟩],
  [⟨15,107,2805,4240,53219953800,1,1⟩],
  [⟨16,107,2871,4240,54914553138,1,1⟩],
  [⟨16,107,2937,4240,56634180435,1,1⟩],
  [⟨16,107,3003,4240,58378778492,1,1⟩],
  [⟨17,107,3069,4240,60148276513,1,1⟩]
]
theorem coverage : scans summitTry10 home far = true := by decide +kernel
theorem valid : summitTry10.Checked := by
  have h := coverage
  let W := summitTry10
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)
end PasssummitTry10

theorem summitRetry {b u : ℕ} (h : bottom7110 u ≤ b) (h' : ¬ retryBottom u ≤ b) :
    ∃ W : Trial, W.Checked ∧ W.limits=[] ∧ W.r ≤ b ∧ W.t ≤ u ∧
      Ahead b u (price7110 b u) W.z ∧ 35000000000000000 + 251 + W.price (109-u) < target ∧
      firstFee b u 35000000000000000 := by
  have who : (b=42 ∧ u=8) ∨ (b=29 ∧ u=12) ∨ (b=17 ∧ u=14) ∨ (b=37 ∧ u=10) := by
    unfold retryBottom at h'
    split at h'
    · rename_i hu
      subst u
      rw [show bottom7110 8 = 42 by decide +kernel] at h
      omega
    split at h'
    · rename_i hu
      subst u
      rw [show bottom7110 12 = 29 by decide +kernel] at h
      omega
    split at h'
    · rename_i hu
      subst u
      rw [show bottom7110 14 = 17 by decide +kernel] at h
      omega
    split at h'
    · rename_i hu
      subst u
      rw [show bottom7110 10 = 37 by decide +kernel] at h
      omega
    exact (h' h).elim
  rcases who with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨summitTry8,PasssummitTry8.valid,rfl,by decide,by decide,
      by decide +kernel,by decide +kernel,Or.inr ⟨?_,?_⟩⟩
    · exact openingLight.sound (l:=42) (by decide +kernel) le_rfl
    · exact startWindowI.sound (D:=⟨42,42,1640,1640,6586057003,1,1⟩) (by decide +kernel) (by decide) le_rfl le_rfl
  · refine ⟨summitTry12,PasssummitTry12.valid,rfl,by decide,by decide,
      by decide +kernel,by decide +kernel,Or.inr ⟨?_,?_⟩⟩
    · exact openingLight.sound (l:=29) (by decide +kernel) le_rfl
    · exact startWindowI.sound (D:=⟨29,29,1120,1120,6932050009,1,1⟩) (by decide +kernel) (by decide) le_rfl le_rfl
  · refine ⟨summitTry14,PasssummitTry14.valid,rfl,by decide,by decide,
      by decide +kernel,by decide +kernel,Or.inr ⟨?_,?_⟩⟩
    · exact openingLight.sound (l:=17) (by decide +kernel) le_rfl
    · exact startWindowI.sound (D:=⟨17,17,759,759,7310427101,1,1⟩) (by decide +kernel) (by decide) le_rfl le_rfl
  · refine ⟨summitTry10,PasssummitTry10.valid,rfl,by decide,by decide,
      by decide +kernel,by decide +kernel,Or.inr ⟨?_,?_⟩⟩
    · exact openingLight.sound (l:=37) (by decide +kernel) le_rfl
    · exact startWindowI.sound (D:=⟨37,37,1440,1440,7034510223,1,1⟩) (by decide +kernel) (by decide) le_rfl le_rfl
end Aster71.Tests
end
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}


section
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {ρ : K →+* k} {A Q : Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f

theorem Result.bounds (h : Result ρ f A Q) : Bounds (toE A) (toE Q) := by
  refine ⟨WeightCap.of_total ?_,?_,WeightCap.of_total ?_,?_⟩
  · rw [base_degree];exact h.left.1
  · have hh := h.left.2
    rw [←base_index (E:=E)] at hh
    exact fun a ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
  · rw [base_degree];exact h.right.1
  · have hh := h.right.2
    rw [←base_index (E:=E)] at hh
    exact fun a ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh

theorem Result.law (h : Result ρ f A Q) (hd : NaturalDeriv k d) :
    ∀ z ∈ f.labels, 24 * eval (jets z) (toE A) = eval (jets z) (toE Q) * d (jets z 3) := by
  intro z hz
  let L := (f.g z).map ρ
  change 24 * eval (point E L) (toE A) = eval (point E L) (toE Q) *
      d (algebraMap (Polynomial k) E (state L 3))
  rw [read_field,read_field,hd,←map_ofNat (algebraMap (Polynomial k) E),
    ←map_mul,←map_mul]
  exact congrArg _ ((h.hits z hz).trans (mul_comm ..))
end
end Aster71.Contact.JointSeed.Fourth
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem price_fast (mini : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (he : fastFee b u) (hu : u ≤ 109)
    (mode : (b ≤ 198 ∧ u ≤ 87) ∨ ∃ F G q, Bounds F G ∧ G ≠ 0 ∧ PolyBox k q G ∧
      q ≤ 1100000000 ∧ ∀ z ∈ f.labels, 24 * eval (y z) F = eval (y z) G * g.d (y z 3)) :
    T.card ≤ price7110 b u := by
  obtain ⟨n,h₀,hnn,hs₀,he⟩ := he
  refine le_trans (le_of_lt ?_) hnn
  have hx := mini.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine FastLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by norm_num) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)
  have he : Speeds B l 394 169 := ht.speed
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117532 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_reduced he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) (by decide) (by decide) (by decide)
      (h.toTypeCap.model ht.toRoom).law
      (mode.imp_right (by
        rintro ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,h₅⟩
        exact ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,fun z hz => h₅ z (h.inside (hS hz))⟩))
      h.active h.small hu h.prime hR hm
      ⟨V,hV,hdeg.trans (by decide),hfw,hsf,hv⟩
  rcases mode with ⟨hb,hu'⟩ | ⟨X₀,Y₀,q,hb,hg,hG,hq,hlaw⟩
  · exact (hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
      (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  exact (hb.curves hj he (by decide) (by decide) hg
    (fun z hz => hlaw z (h.inside (hS hz))) g.rates (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Full
end Aster71.Layers
end

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests

theorem credit_add (hF : F ≠ 0) (hG : G ≠ 0) :
    price7110 F.totalDegree (index F) + price7110 G.totalDegree (index G) ≤
    price7110 (F*G).totalDegree (index (F*G)) := by
  rw [totalDegree_mul_of_isDomain hF hG, index_mul hF hG]
  have h₀ := index_le_degree F
  have h₁ := index_le_degree G
  unfold price7110
  omega

theorem spread_fast (hr : R ≠ 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (h : ∀ H, Atom R H → (locus y T H).card ≤ price7110 H.totalDegree (index H)) :
    (locus y T R).card ≤ R.totalDegree + price7110 R.totalDegree (index R) := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hr rfl)
  | h₂ F hF => simp [locus_unit hF]
  | h₃ F H hF hp ih =>
    have h₀ : (locus y T H).card ≤ H.totalDegree + price7110 H.totalDegree (index H) := by
      rcases Nat.eq_zero_or_pos (index H) with he|he
      · exact (locus_zero hp he hj).trans (Nat.le_add_right ..)
      exact (h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
    have h₁ := ih hF (fun G hG =>
      h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
    rw [locus_mul]
    have h₃ := credit_add hp.ne_zero hF
    have h₄ := totalDegree_mul_of_isDomain hp.ne_zero hF
    exact (card_union_le ..).trans (by omega)

end Aster71.Raw
end

noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}

open JointSeed.Fourth

def MotionData (g : Concrete k fam jets) : Prop :=
  ∃ (X₀ Y₀ : MvPolynomial Coord E) (w : ℕ), Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧ PolyBox k w Y₀ ∧
    w ≤ 1100000000 ∧ ∀ z ∈ fam.labels, 24 * eval (jets z) X₀ = eval (jets z) Y₀ * g.d (jets z 3)

set_option maxHeartbeats 3200000 in
theorem fast_launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132078) (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ F, Launch ρ fam F E ∧ ((F.totalDegree ≤ 198 ∧ Raw.index F ≤ 87) ∨ MotionData (ρ:=ρ) g) := by
  obtain ⟨A,Q,h⟩ := exists_equation ρ fam fit
  by_cases hQ : Q = 0
  · subst Q
    have hn : A ≠ 0 := h.live.resolve_right (by simp)
    refine ⟨A,⟨hn,h.left.1.trans (by decide),h.left.2.trans (by decide),h.fh.trans (by decide),?_⟩,
      Or.inl h.left⟩
    intro z hz
    have hh := h.law g.properties.deriv z hz
    rw [map_zero,map_zero,zero_mul] at hh
    have h₂ : (24:E) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr (by decide)
    exact (mul_eq_zero.mp hh).resolve_left h₂
  obtain ⟨F,hF⟩ := launch (E:=E) ρ fam fit
  have hQ' : toE Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr hQ
  exact ⟨F,hF,Or.inr ⟨toE A,toE Q,147*178324-132078,h.bounds,hQ',
    polyBox_map (altitude_iff.mp h.gh.le),by decide,h.law g.properties.deriv⟩⟩

set_option maxHeartbeats 9000000 in
theorem Launch.fast_first (h : Launch ρ fam F E) (hc : fam.labels.card = 250220000000000000)
    (fit : Fits fam 132078) (g : Concrete k fam jets)
    (mode : (F.totalDegree ≤ 198 ∧ Raw.index F ≤ 87) ∨ MotionData g) :
    ∃ H, Atom F H ∧ ((Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) ∨
      Edge H.totalDegree (Raw.index H)) ∧
      price7110 H.totalDegree (Raw.index H) < (hits fam jets H).card := by
  by_contra! no
  have cap (H) (hH : Atom F H) : (locus jets fam.labels H).card ≤ price7110 H.totalDegree (Raw.index H) := by
    by_contra! hn
    have hl : focusOnly.price (Raw.index H) < (hits fam jets H).card := by
      have hle : focusOnly.price (Raw.index H) ≤ price7110 H.totalDegree (Raw.index H) := by
        have hd := index_le_degree H
        change 2000 * Raw.index H * 1000000000000 ≤ (1980 * max (Raw.index H) (3 * H.totalDegree - 644) + 137 * H.totalDegree) * 1000000000000
        omega
      exact hle.trans_lt hn
    have hg : Excess fam jets F 1 H focusOnly := by
      refine ⟨hH,by simpa using hH.divides,?_⟩
      rw [sites_one]
      exact hl
    have hd := Reserve.one (W:=focusOnly) fam jets F rfl rfl
    have hq := fun x hx => (site_mem.mp (show x ∈ sites fam jets 1 H from hx)).1.2
    have hx := (degree_factor h.ne hH.divides).trans h.low
    have hi := (index_factor h.ne hH.divides).trans h.thin
    have hu : PolyBox k (186*178324) (toE H) :=
      polyBox_map (altitude_iff.mp ((altitude_factors _ h.ne hH.divides).trans h.head.le))
    obtain ⟨hf,ha,_⟩ := PassfocusOnly.valid.focus g hg.incidence hd.prior hq hg.positive
      (by change H.totalDegree+0≤251;omega) (by change Raw.index H+0≤109;omega)
      hu (by decide) hg.large.le
    have low := hf.low
    have he : broad.limit (Raw.index H) < H.totalDegree := by
      by_contra! hh
      have small : Raw.index H ≤ 12 := by
        by_contra! hbig
        have hu : broad.limit (Raw.index H) = 0 := by
          unfold broad Trial.limit
          rw [List.getElem?_eq_none (by simp;omega)]
          rfl
        exact hH.degree_pos.not_ge (hh.trans hu.le)
      exact (no H hH (Or.inl ⟨small,hh⟩)).not_gt hn
    by_cases hover : 66 ≤ Raw.index H ∧ top7110 (Raw.index H) < H.totalDegree
    · have htest := fastScan.sound fastReady hover.1 hi (index_le_degree H) hover.2 hx low
      have hh := hf.price_fast (tiny_supply ρ fam (fun {_} hz => fit _ hz))
        (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
        g hd.prior hq ha hu (by decide) htest hi
        (mode.imp_left (fun hsmall => ⟨(degree_factor h.ne hH.divides).trans hsmall.1,
          (index_factor h.ne hH.divides).trans hsmall.2⟩))
      rw [sites_one] at hh
      exact hn.not_ge hh
    by_cases hmid : 42 ≤ Raw.index H ∧ Raw.index H ≤ 65 ∧ 198 ≤ H.totalDegree
    · have hh := hf.price_mid (tiny_supply ρ fam (fun {_} hz => fit _ hz))
        (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
        g hd.prior hq ha hu (by decide) hmid.1 hmid.2.1 hmid.2.2 hx
      rw [sites_one] at hh
      exact hn.not_ge hh
    have clear : bottom7110 (Raw.index H) ≤ H.totalDegree ∧ H.totalDegree ≤ top7110 (Raw.index H) := by
      by_contra! hbad
      by_cases h65 : Raw.index H = 65
      · have hh : top7110 (Raw.index H) = 197 := by rw [h65]; decide +kernel
        have hl : bottom7110 (Raw.index H) = 22 := by rw [h65]; decide +kernel
        have hi' := index_le_degree H
        omega
      have hw := low_window low hi
      have hd := index_le_degree H
      split at hw
      · exact (no H hH (Or.inr ⟨low,by omega,hd,he,by omega⟩)).not_gt hn
      · split at hw
        · exact (no H hH (Or.inr ⟨low,by omega,hd,he,by omega⟩)).not_gt hn
        · omega
    by_cases hs : retryBottom (Raw.index H) ≤ H.totalDegree
    case neg =>
      obtain ⟨W,hW,hempty,hr,ht,ho,hlim,hprice⟩ := summitRetry clear.1 hs
      have hh := hf.price_start (n:=35000000000000000) (tiny_supply ρ fam (fun {_} hz => fit _ hz))
        (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
        g hd.prior hq ha hu (by decide) (by decide) hprice low
      rw [sites_one] at hh
      have seed : Seed fam jets F :=
        ⟨h.ne,h.low,h.thin,h.higher,h.vanishes,hc.symm⟩
      obtain ⟨active,_⟩ := hg.focus g seed PassfocusOnly.valid hd
      have high : Rich fam jets F H (price7110 H.totalDegree (Raw.index H)) :=
        ⟨hH,active.full,hn⟩
      have reserve := high.reserve g.toSetup hr ht ho.sound
      obtain ⟨G,hG⟩ := seed.retry (W:=W) g.toSetup hH.divides
        (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hh.le 251) _) hlim)
      obtain ⟨strong,hzero⟩ := hG.focus g seed hW reserve
      have hpositive := strong.toAtom.degree_pos
      simp [Trial.limit,hempty] at hzero
      omega
    obtain ⟨n₀,hpos,hle,Hstart⟩ := screenScan.sound screened low low hi hs clear.2
    have hh := hf.price_start (tiny_supply ρ fam (fun {_} hz => fit _ hz))
      (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
      g hd.prior hq ha hu (by decide) hpos Hstart low
    rw [sites_one] at hh
    exact hn.not_ge (hh.le.trans hle)
  have ht := spread_fast h.ne g.jets.values cap
  have he : locus jets fam.labels F = fam.labels := filter_true_of_mem h.vanishes
  rw [he,hc] at ht
  change 250220000000000000 ≤ F.totalDegree+(1980*max (Raw.index F) (3*F.totalDegree-644)+137*F.totalDegree)*1000000000000 at ht
  have := h.low
  have := h.thin
  omega

end Aster71.Contact
end
