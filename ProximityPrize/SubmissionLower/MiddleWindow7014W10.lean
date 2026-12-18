import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win10)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w10_0 := movingWindow win10 (57, 17, 8, 17) (140, 45, 20, 45)

private def data_w10_0 : FastRevData :=
  { B := 360006202968467211, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 58001, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 202, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 215031, b00 := 75225655646400, b01 := 0, b02 := 69350890157824, b03 := 326479345505376, b04 := 0, c10 := 691434506119823, c11 := 16489545908888, c12 := 485622112414757, c13 := 3083066455747292, c14 := 722490030, m00 := 0, m01 := 151280156813, m02 := 1985173759277, m03 := 12464701233286, m04 := 1745260, m10 := 151280156813, m11 := -59465226247119, m12 := 0, m13 := 59313946090307, m14 := 41, m20 := 1985173759277, m21 := 0, m22 := -145542468406461, m23 := 71778647323593, m24 := 1406957, m30 := 12464701233286, m31 := 59313946090307, m32 := 71778647323593, m33 := -71778647323592, m34 := 8029008, m40 := 1745260, m41 := 41, m42 := 1406957, m43 := 8029008, m44 := 0, e0 := 31299335442654, e1 := 0, e2 := 0, e3 := 386374641588102, e4 := 35405562, EB := 9217431210534513, p0 := ⟨0, 80, 27032554022012, 58, 119847517649249, 48, 221726431356783, 43, 308150298516507, 43, 83319857121276, 39, 0, 36, 0, 29⟩, p1 := ⟨1664075917211, 25, 53354986534466, 18, 0, 15, 110347523805916, 13, 6058501329104, 13, 0, 13, 0, 12, 0, 9⟩, p2 := ⟨2434212522872, 12, 17961910639866, 8, 0, 7, 434591361876623, 6, 0, 6, 978942943876497, 6, 0, 5, 0, 3⟩, p3 := ⟨0, 25, 73073924400831, 18, 680079812390509, 15, 801162430417690, 13, 1108311002476245, 13, 0, 13, 0, 12, 0, 9⟩ }

private def tight_w10_0 : FastRevData :=
  { B := 360006202968467211, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 58001, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 202, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 215031, b00 := 75225655646400, b01 := 0, b02 := 69350890157824, b03 := 326479345505376, b04 := 0, c10 := 691434506119823, c11 := 16489545908888, c12 := 485622112414757, c13 := 3083066455747292, c14 := 722490030, m00 := 0, m01 := 151280156813, m02 := 1972116782284, m03 := 11213958747889, m04 := 1544304, m10 := 151280156813, m11 := -60229596339539, m12 := 0, m13 := 60078316182727, m14 := 41, m20 := 1972116782284, m21 := 0, m22 := -144556666643513, m23 := 71292274930615, m24 := 1395238, m30 := 11213958747889, m31 := 60078316182727, m32 := 71292274930615, m33 := -71292274930614, m34 := 7537537, m40 := 1544304, m41 := 41, m42 := 1395238, m43 := 7537537, m44 := 0, e0 := 31299335442654, e1 := 0, e2 := 0, e3 := 386374641588102, e4 := 35405562, EB := 9217431210534513, p0 := ⟨0, 80, 27032554022012, 58, 119847517649249, 48, 221726431356783, 43, 308150298516507, 43, 83319857121276, 39, 0, 36, 0, 29⟩, p1 := ⟨1664075917211, 25, 53354986534466, 18, 0, 15, 110347523805916, 13, 6058501329104, 13, 0, 13, 0, 12, 0, 9⟩, p2 := ⟨2434212522872, 12, 17961910639866, 8, 0, 7, 434591361876623, 6, 0, 6, 978942943876497, 6, 0, 5, 0, 3⟩, p3 := ⟨0, 25, 73073924400831, 18, 680079812390509, 15, 801162430417690, 13, 1108311002476245, 13, 0, 13, 0, 12, 0, 9⟩ }

private theorem hdata_w10_0 : mkFastRevData { moving_w10_0 with tight := false } = data_w10_0 := by decide +kernel

private theorem htight_w10_0 : mkFastRevData { moving_w10_0 with tight := true } = tight_w10_0 := by decide +kernel

private theorem guards_w10_0_ok : reverseGuardsBool moving_w10_0 = true := by decide +kernel

private theorem rev_w10_0_lo :
    checkBoxFuel data_w10_0 288121389699991259 23 0 data_w10_0.u1d 0 data_w10_0.u1t 0 (cutLevel moving_w10_0 - 1) 0 data_w10_0.u1w = true := by
  decide +kernel

private theorem rev_w10_0_hi :
    checkBoxFuel tight_w10_0 288121389699991259 23 0 tight_w10_0.u1d 0 tight_w10_0.u1t (cutLevel moving_w10_0) tight_w10_0.u1u 0 tight_w10_0.u1w = true := by
  decide +kernel

private theorem rev_w10_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w10_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w10_0 Xstar) Xstar ≤ 288121389699991259 :=
  reverse_check_cut (W := moving_w10_0) hdata_w10_0 htight_w10_0 rev_w10_0_lo rev_w10_0_hi hch hle

private def moving_w10_1 := movingWindow win10 (39, 17, 8, 17) (140, 45, 20, 45)

private def data_w10_1 : FastRevData :=
  { B := 348682920033932974, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 58001, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 202, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 215031, b00 := 75225655646400, b01 := 0, b02 := 69350890157824, b03 := 326479345505376, b04 := 0, c10 := 689160576110274, c11 := 16489542038330, c12 := 465282048232715, c13 := 2922850040570803, c14 := 640572262, m00 := 0, m01 := 151280156813, m02 := 1978781636076, m03 := 12423152432478, m04 := 1738144, m10 := 151280156813, m11 := -53033013310139, m12 := 0, m13 := 52881733153327, m14 := 23, m20 := 1978781636076, m21 := 0, m22 := -132588552807682, m23 := 65304885585804, m24 := 1176989, m30 := 12423152432478, m31 := 52881733153327, m32 := 65304885585804, m33 := -65304885585803, m34 := 6553341, m40 := 1738144, m41 := 23, m42 := 1176989, m43 := 6553341, m44 := 0, e0 := 31206091465739, e1 := 0, e2 := 0, e3 := 368672927705906, e4 := 32177373, EB := 9006435428947316, p0 := ⟨0, 80, 27074257287071, 58, 119429297173571, 48, 220924457119922, 43, 306983654074547, 43, 83000564799372, 39, 0, 36, 0, 29⟩, p1 := ⟨1664078466947, 25, 47034660354275, 18, 0, 15, 103681288922616, 13, 5946934377942, 13, 0, 13, 0, 12, 0, 9⟩, p2 := ⟨0, 12, 14561051267525, 8, 0, 7, 414129919735330, 6, 0, 6, 930868177612301, 6, 0, 5, 0, 3⟩, p3 := ⟨0, 25, 50895060086550, 18, 646223264368838, 15, 784278671650325, 13, 1052465913734196, 13, 0, 13, 0, 12, 0, 9⟩ }

private def tight_w10_1 : FastRevData :=
  { B := 348682920033932974, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 58001, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 202, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 215031, b00 := 75225655646400, b01 := 0, b02 := 69350890157824, b03 := 326479345505376, b04 := 0, c10 := 689160576110274, c11 := 16489542038330, c12 := 465282048232715, c13 := 2922850040570803, c14 := 640572262, m00 := 0, m01 := 151280156813, m02 := 1965809887392, m03 := 11177694102259, m04 := 1538039, m10 := 151280156813, m11 := -53824460436441, m12 := 0, m13 := 53673180279629, m14 := 23, m20 := 1965809887392, m21 := 0, m22 := -131667558651166, m23 := 64850874381888, m24 := 1167210, m30 := 11177694102259, m31 := 53673180279629, m32 := 64850874381888, m33 := -64850874381887, m34 := 6211384, m40 := 1538039, m41 := 23, m42 := 1167210, m43 := 6211384, m44 := 0, e0 := 31206091465739, e1 := 0, e2 := 0, e3 := 368672927705906, e4 := 32177373, EB := 9006435428947316, p0 := ⟨0, 80, 27074257287071, 58, 119429297173571, 48, 220924457119922, 43, 306983654074547, 43, 83000564799372, 39, 0, 36, 0, 29⟩, p1 := ⟨1664078466947, 25, 47034660354275, 18, 0, 15, 103681288922616, 13, 5946934377942, 13, 0, 13, 0, 12, 0, 9⟩, p2 := ⟨0, 12, 14561051267525, 8, 0, 7, 414129919735330, 6, 0, 6, 930868177612301, 6, 0, 5, 0, 3⟩, p3 := ⟨0, 25, 50895060086550, 18, 646223264368838, 15, 784278671650325, 13, 1052465913734196, 13, 0, 13, 0, 12, 0, 9⟩ }

private theorem hdata_w10_1 : mkFastRevData { moving_w10_1 with tight := false } = data_w10_1 := by decide +kernel

private theorem htight_w10_1 : mkFastRevData { moving_w10_1 with tight := true } = tight_w10_1 := by decide +kernel

private theorem guards_w10_1_ok : reverseGuardsBool moving_w10_1 = true := by decide +kernel

private theorem rev_w10_1_lo :
    checkBoxFuel data_w10_1 286326287872772011 23 0 data_w10_1.u1d 0 data_w10_1.u1t 0 (cutLevel moving_w10_1 - 1) 0 data_w10_1.u1w = true := by
  decide +kernel

private theorem rev_w10_1_hi :
    checkBoxFuel tight_w10_1 286326287872772011 23 0 tight_w10_1.u1d 0 tight_w10_1.u1t (cutLevel moving_w10_1) tight_w10_1.u1u 0 tight_w10_1.u1w = true := by
  decide +kernel

private theorem rev_w10_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w10_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w10_1 Xstar) Xstar ≤ 286326287872772011 :=
  reverse_check_cut (W := moving_w10_1) hdata_w10_1 htight_w10_1 rev_w10_1_lo rev_w10_1_hi hch hle

private def moving_w10_2 := movingWindow (reuseWindow win10) (58, 13, 6, 13) (58, 13, 6, 13)

private def data_w10_2 : FastRevData :=
  { B := 330868314718288647, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 58001, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 202, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 215031, b00 := 75225655646400, b01 := 0, b02 := 69350890157824, b03 := 326479345505376, b04 := 0, c10 := 659329339233688, c11 := 33211331078075, c12 := 483582217685094, c13 := 3090760408871628, c14 := 145051201, m00 := 0, m01 := 304691020061, m02 := 1890246060006, m03 := 11732536212644, m04 := 301561, m10 := 304691020061, m11 := -64052870331179, m12 := 0, m13 := 63748179311119, m14 := 46, m20 := 1890246060006, m21 := 0, m22 := -152851677107529, m23 := 75480715523762, m24 := 309756, m30 := 11732536212644, m31 := 63748179311119, m32 := 75480715523762, m33 := -75480715523761, m34 := 1752255, m40 := 301561, m41 := 46, m42 := 309756, m43 := 1752255, m44 := 0, e0 := 26804522466737, e1 := 0, e2 := 0, e3 := 367445019995544, e4 := 6901255, EB := 8983404060404178, p0 := ⟨0, 80, 21147162619778, 58, 115419690426227, 48, 213628235887650, 43, 299153925389059, 43, 81122265353691, 39, 0, 36, 0, 29⟩, p1 := ⟨3351594704679, 25, 59626129323261, 18, 0, 15, 122067387566290, 13, 6989050120214, 13, 0, 13, 0, 12, 0, 9⟩, p2 := ⟨5149844588927, 12, 16703401260036, 8, 0, 7, 440007439435883, 6, 0, 6, 1001306649083288, 6, 0, 5, 0, 3⟩, p3 := ⟨0, 25, 74252623441117, 18, 685776138862113, 15, 784799217071269, 13, 1131905960342549, 13, 0, 13, 0, 12, 0, 9⟩ }

private def tight_w10_2 : FastRevData :=
  { B := 330868314718288647, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 58001, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 202, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 215031, b00 := 75225655646400, b01 := 0, b02 := 69350890157824, b03 := 326479345505376, b04 := 0, c10 := 659329339233688, c11 := 33211331078075, c12 := 483582217685094, c13 := 3090760408871628, c14 := 145051201, m00 := 0, m01 := 304691020061, m02 := 1877240223859, m03 := 10487819738094, m04 := 265637, m10 := 304691020061, m11 := -64808242220679, m12 := 0, m13 := 64503551200619, m14 := 46, m20 := 1877240223859, m21 := 0, m22 := -151859982101281, m23 := 74991370938712, m24 := 307180, m30 := 10487819738094, m31 := 64503551200619, m32 := 74991370938712, m33 := -74991370938711, m34 := 1622012, m40 := 265637, m41 := 46, m42 := 307180, m43 := 1622012, m44 := 0, e0 := 26804522466737, e1 := 0, e2 := 0, e3 := 367445019995544, e4 := 6901255, EB := 8983404060404178, p0 := ⟨0, 80, 21147162619778, 58, 115419690426227, 48, 213628235887650, 43, 299153925389059, 43, 81122265353691, 39, 0, 36, 0, 29⟩, p1 := ⟨3351594704679, 25, 59626129323261, 18, 0, 15, 122067387566290, 13, 6989050120214, 13, 0, 13, 0, 12, 0, 9⟩, p2 := ⟨5149844588927, 12, 16703401260036, 8, 0, 7, 440007439435883, 6, 0, 6, 1001306649083288, 6, 0, 5, 0, 3⟩, p3 := ⟨0, 25, 74252623441117, 18, 685776138862113, 15, 784799217071269, 13, 1131905960342549, 13, 0, 13, 0, 12, 0, 9⟩ }

private theorem hdata_w10_2 : mkFastRevData { moving_w10_2 with tight := false } = data_w10_2 := by decide +kernel

private theorem htight_w10_2 : mkFastRevData { moving_w10_2 with tight := true } = tight_w10_2 := by decide +kernel

private theorem guards_w10_2_ok : reverseGuardsBool moving_w10_2 = true := by decide +kernel

private theorem rev_w10_2_lo :
    checkBoxFuel data_w10_2 260750424340626732 23 0 data_w10_2.u1d 0 data_w10_2.u1t 0 (cutLevel moving_w10_2 - 1) 0 data_w10_2.u1w = true := by
  decide +kernel

private theorem rev_w10_2_hi :
    checkBoxFuel tight_w10_2 260750424340626732 23 0 tight_w10_2.u1d 0 tight_w10_2.u1t (cutLevel moving_w10_2) tight_w10_2.u1u 0 tight_w10_2.u1w = true := by
  decide +kernel

private theorem rev_w10_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w10_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w10_2 Xstar) Xstar ≤ 260750424340626732 :=
  reverse_check_cut (W := moving_w10_2) hdata_w10_2 htight_w10_2 rev_w10_2_lo rev_w10_2_hi hch hle

private def moving_w10_3 := movingWindow (reuseWindow win10) (44, 10, 5, 10) (44, 10, 5, 10)

private def data_w10_3 : FastRevData :=
  { B := 306556119802454215, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 58001, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 202, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 215031, b00 := 75225655646400, b01 := 0, b02 := 69350890157824, b03 := 326479345505376, b04 := 0, c10 := 617635516017779, c11 := 33211328712734, c12 := 392089924893677, c13 := 2871826692435613, c14 := 107138305, m00 := 0, m01 := 304691020061, m02 := 1361990604005, m03 := 11163920902726, m04 := 225705, m10 := 304691020061, m11 := -58085425644014, m12 := 0, m13 := 57780734623954, m14 := 35, m20 := 1361990604005, m21 := 0, m22 := -139251301657363, m23 := 68944655526680, m24 := 117361, m30 := 11163920902726, m31 := 57780734623954, m32 := 68944655526680, m33 := -68944655526679, m34 := 1337396, m40 := 225705, m41 := 35, m42 := 117361, m43 := 1337396, m44 := 0, e0 := 23945932872569, e1 := 0, e2 := 0, e3 := 342924193180048, e4 := 4823715, EB := 8553449537678439, p0 := ⟨0, 80, 13296094922232, 58, 109131180058736, 48, 204119499727639, 43, 286550546908376, 43, 80071424676508, 39, 0, 36, 0, 29⟩, p1 := ⟨3351596262851, 25, 53747782994963, 18, 0, 15, 115850843365507, 13, 6905778069929, 13, 0, 13, 0, 12, 0, 9⟩, p2 := ⟨0, 12, 2033096784947, 8, 0, 7, 388518796452178, 6, 0, 6, 936738707721049, 6, 0, 5, 0, 3⟩, p3 := ⟨0, 25, 39785113900257, 18, 642554100811218, 15, 751340560652326, 13, 1072176262155787, 13, 0, 13, 0, 12, 0, 9⟩ }

private def tight_w10_3 : FastRevData :=
  { B := 306556119802454215, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 58001, u1d := 80, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 3, u9w := 9, u9a := 202, q1d := 160, q1t := 51, q1u := 24, q1w := 51, A1 := 215031, b00 := 75225655646400, b01 := 0, b02 := 69350890157824, b03 := 326479345505376, b04 := 0, c10 := 617635516017779, c11 := 33211328712734, c12 := 392089924893677, c13 := 2871826692435613, c14 := 107138305, m00 := 0, m01 := 304691020061, m02 := 1350699987075, m03 := 9927145573544, m04 := 198254, m10 := 304691020061, m11 := -58856059788482, m12 := 0, m13 := 58551368768422, m14 := 35, m20 := 1350699987075, m21 := 0, m22 := -138307728671002, m23 := 68478514341965, m24 := 116388, m30 := 9927145573544, m31 := 58551368768422, m32 := 68478514341965, m33 := -68478514341964, m34 := 1239338, m40 := 198254, m41 := 35, m42 := 116388, m43 := 1239338, m44 := 0, e0 := 23945932872569, e1 := 0, e2 := 0, e3 := 342924193180048, e4 := 4823715, EB := 8553449537678439, p0 := ⟨0, 80, 13296094922232, 58, 109131180058736, 48, 204119499727639, 43, 286550546908376, 43, 80071424676508, 39, 0, 36, 0, 29⟩, p1 := ⟨3351596262851, 25, 53747782994963, 18, 0, 15, 115850843365507, 13, 6905778069929, 13, 0, 13, 0, 12, 0, 9⟩, p2 := ⟨0, 12, 2033096784947, 8, 0, 7, 388518796452178, 6, 0, 6, 936738707721049, 6, 0, 5, 0, 3⟩, p3 := ⟨0, 25, 39785113900257, 18, 642554100811218, 15, 751340560652326, 13, 1072176262155787, 13, 0, 13, 0, 12, 0, 9⟩ }

private theorem hdata_w10_3 : mkFastRevData { moving_w10_3 with tight := false } = data_w10_3 := by decide +kernel

private theorem htight_w10_3 : mkFastRevData { moving_w10_3 with tight := true } = tight_w10_3 := by decide +kernel

private theorem guards_w10_3_ok : reverseGuardsBool moving_w10_3 = true := by decide +kernel

private theorem rev_w10_3_lo :
    checkBoxFuel data_w10_3 250057196968291419 23 0 data_w10_3.u1d 0 data_w10_3.u1t 0 (cutLevel moving_w10_3 - 1) 0 data_w10_3.u1w = true := by
  decide +kernel

private theorem rev_w10_3_hi :
    checkBoxFuel tight_w10_3 250057196968291419 23 0 tight_w10_3.u1d 0 tight_w10_3.u1t (cutLevel moving_w10_3) tight_w10_3.u1u 0 tight_w10_3.u1w = true := by
  decide +kernel

private theorem rev_w10_3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w10_3.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w10_3 Xstar) Xstar ≤ 250057196968291419 :=
  reverse_check_cut (W := moving_w10_3) hdata_w10_3 htight_w10_3 rev_w10_3_lo rev_w10_3_hi hch hle

theorem price_w10 : AdaptiveCover win10 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (57, 17, 8, 17) at h₀
  change leCap4 (addCap4 s₁ m₁) (140, 45, 20, 45) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 81
  · by_cases hc : s₀.1 ≤ 17
    · left
      refine ⟨(57, 17, 8, 17), (140, 45, 20, 45), (17, 17, 8, 17), (81, 45, 20, 45),
        288121389699991259, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w10_0_ok, fun hch hle => rev_w10_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (57, 17, 8, 17)
        simp only [leCap4]; omega
      · change leCap4 m₁ (140, 45, 20, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(39, 17, 8, 17), (140, 45, 20, 45), (57, 17, 8, 17), (81, 45, 20, 45),
        286326287872772011, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w10_1_ok, fun hch hle => rev_w10_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (39, 17, 8, 17)
        simp only [leCap4]; omega
      · change leCap4 m₁ (140, 45, 20, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 31
  · by_cases hc : s₀.1 ≤ 17
    · left
      refine ⟨(57, 17, 8, 17), (140, 45, 20, 45), (17, 17, 8, 17), (140, 31, 15, 31),
        288121389699991259, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w10_0_ok, fun hch hle => rev_w10_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (57, 17, 8, 17)
        simp only [leCap4]; omega
      · change leCap4 m₁ (140, 45, 20, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(39, 17, 8, 17), (140, 45, 20, 45), (57, 17, 8, 17), (140, 31, 15, 31),
        286326287872772011, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w10_1_ok, fun hch hle => rev_w10_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (39, 17, 8, 17)
        simp only [leCap4]; omega
      · change leCap4 m₁ (140, 45, 20, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 95
  · right
    refine ⟨(58, 13, 6, 13), (58, 13, 6, 13), (0, 0, 0, 0), (95, 45, 20, 45),
      260750424340626732, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w10_2_ok, fun hch hle => rev_w10_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (58, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (58, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 34
  · right
    refine ⟨(58, 13, 6, 13), (58, 13, 6, 13), (0, 0, 0, 0), (140, 34, 17, 34),
      260750424340626732, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w10_2_ok, fun hch hle => rev_w10_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (58, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (58, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(44, 10, 5, 10), (44, 10, 5, 10), (0, 0, 0, 0), (140, 45, 20, 45),
    250057196968291419, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w10_3_ok, fun hch hle => rev_w10_3_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (44, 10, 5, 10)
    simp only [leCap4]; omega
  · change leCap4 m₁ (44, 10, 5, 10)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
