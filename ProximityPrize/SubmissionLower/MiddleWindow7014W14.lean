import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win14)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w14_0 := movingWindow win14 (53, 16, 7, 16) (139, 45, 21, 45)

private def data_w14_0 : FastRevData :=
  { B := 344913775643267059, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 62703, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 279, q1d := 163, q1t := 51, q1u := 24, q1w := 51, A1 := 127689, b00 := 75450660566400, b01 := 0, b02 := 69558323265024, b03 := 327455866858176, b04 := 0, c10 := 680516600548715, c11 := 16704743294630, c12 := 521571105586670, c13 := 3061120182713617, c14 := 682137426, m00 := 0, m01 := 149149450379, m02 := 2221995486787, m03 := 12144568749247, m04 := 1637422, m10 := 149149450379, m11 := -58837498267657, m12 := 0, m13 := 58688348817279, m14 := 38, m20 := 2221995486787, m21 := 0, m22 := -143887830619837, m23 := 70832917566526, m24 := 1683624, m30 := 12144568749247, m31 := 58688348817279, m32 := 70832917566526, m33 := -70832917566525, m34 := 7349586, m40 := 1637422, m41 := 38, m42 := 1683624, m43 := 7349586, m44 := 0, e0 := 141774062453965, e1 := 0, e2 := 0, e3 := 959732181019055, e4 := 133847284, EB := 10055566802887718, p0 := ⟨0, 81, 27441048364704, 59, 85272688012794, 48, 169771846977294, 42, 192596050398270, 39, 203608615751415, 39, 0, 36, 0, 31⟩, p1 := ⟨53424639911598, 25, 26446206253818, 18, 0, 15, 0, 13, 0, 12, 0, 12, 0, 11, 0, 10⟩, p2 := ⟨66345035638706, 12, 174406858910273, 8, 0, 7, 183572733438006, 6, 48569360229330, 5, 1234699351577632, 5, 0, 5, 0, 4⟩, p3 := ⟨0, 25, 0, 19, 343822782277039, 15, 704684825578219, 13, 1033383344638083, 12, 105762788163217, 12, 0, 12, 0, 10⟩ }

private def tight_w14_0 : FastRevData :=
  { B := 344913775643267059, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 62703, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 279, q1d := 163, q1t := 51, q1u := 24, q1w := 51, A1 := 127689, b00 := 75450660566400, b01 := 0, b02 := 69558323265024, b03 := 327455866858176, b04 := 0, c10 := 680516600548715, c11 := 16704743294630, c12 := 521571105586670, c13 := 3061120182713617, c14 := 682137426, m00 := 0, m01 := 149149450379, m02 := 2207306387861, m03 := 10895905850772, m04 := 1446728, m10 := 149149450379, m11 := -59601420901558, m12 := 0, m13 := 59452271451180, m14 := 38, m20 := 2207306387861, m21 := 0, m22 := -142903660991762, m23 := 70348177301952, m24 := 1669596, m30 := 10895905850772, m31 := 59452271451180, m32 := 70348177301952, m33 := -70348177301951, m34 := 6891894, m40 := 1446728, m41 := 38, m42 := 1669596, m43 := 6891894, m44 := 0, e0 := 141774062453965, e1 := 0, e2 := 0, e3 := 959732181019055, e4 := 133847284, EB := 10055566802887718, p0 := ⟨0, 81, 27441048364704, 59, 85272688012794, 48, 169771846977294, 42, 192596050398270, 39, 203608615751415, 39, 0, 36, 0, 31⟩, p1 := ⟨53424639911598, 25, 26446206253818, 18, 0, 15, 0, 13, 0, 12, 0, 12, 0, 11, 0, 10⟩, p2 := ⟨66345035638706, 12, 174406858910273, 8, 0, 7, 183572733438006, 6, 48569360229330, 5, 1234699351577632, 5, 0, 5, 0, 4⟩, p3 := ⟨0, 25, 0, 19, 343822782277039, 15, 704684825578219, 13, 1033383344638083, 12, 105762788163217, 12, 0, 12, 0, 10⟩ }

private theorem hdata_w14_0 : mkFastRevData { moving_w14_0 with tight := false } = data_w14_0 := by decide +kernel

private theorem htight_w14_0 : mkFastRevData { moving_w14_0 with tight := true } = tight_w14_0 := by decide +kernel

private theorem guards_w14_0_ok : reverseGuardsBool moving_w14_0 = true := by decide +kernel

private theorem rev_w14_0_lo :
    checkBoxFuel data_w14_0 287484025297204510 23 0 data_w14_0.u1d 0 data_w14_0.u1t 0 (cutLevel moving_w14_0 - 1) 0 data_w14_0.u1w = true := by
  decide +kernel

private theorem rev_w14_0_hi :
    checkBoxFuel tight_w14_0 287484025297204510 23 0 tight_w14_0.u1d 0 tight_w14_0.u1t (cutLevel moving_w14_0) tight_w14_0.u1u 0 tight_w14_0.u1w = true := by
  decide +kernel

private theorem rev_w14_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w14_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w14_0 Xstar) Xstar ≤ 287484025297204510 :=
  reverse_check_cut (W := moving_w14_0) hdata_w14_0 htight_w14_0 rev_w14_0_lo rev_w14_0_hi hch hle

private def moving_w14_1 := movingWindow win14 (30, 16, 7, 16) (139, 45, 21, 45)

private def data_w14_1 : FastRevData :=
  { B := 331130700433408226, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 62703, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 279, q1d := 163, q1t := 51, q1u := 24, q1w := 51, A1 := 127689, b00 := 75450660566400, b01 := 0, b02 := 69558323265024, b03 := 327455866858176, b04 := 0, c10 := 677628446695488, c11 := 16704740357783, c12 := 495450012508113, c13 := 2856669847103773, c14 := 580723101, m00 := 0, m01 := 149149450379, m02 := 2212771653127, m03 := 12092300358507, m04 := 1628855, m10 := 149149450379, m11 := -50624508512159, m12 := 0, m13 := 50475359061781, m14 := 15, m20 := 2212771653127, m21 := 0, m22 := -127348090493699, m23 := 62567659420287, m24 := 1345257, m30 := 12092300358507, m31 := 50475359061781, m32 := 62567659420287, m33 := -62567659420286, m34 := 5547705, m40 := 1628855, m41 := 15, m42 := 1345257, m43 := 5547705, m44 := 0, e0 := 141063355807949, e1 := 0, e2 := 0, e3 := 894295306514304, e4 := 112925929, EB := 9735468889889516, p0 := ⟨0, 81, 27483880742361, 59, 84907803341817, 48, 168981972525337, 42, 191670689132712, 39, 202628857578696, 39, 0, 36, 0, 31⟩, p1 := ⟨45339012372073, 25, 26324960441246, 18, 0, 15, 0, 13, 0, 12, 0, 12, 0, 11, 0, 10⟩, p2 := ⟨50739307988356, 12, 165763188420923, 8, 0, 7, 174562515914892, 6, 55881465974805, 5, 1148536326731621, 5, 0, 5, 0, 4⟩, p3 := ⟨0, 25, 0, 19, 298010619840492, 15, 660647448722022, 13, 986731486116874, 12, 111482817296189, 12, 0, 12, 0, 10⟩ }

private def tight_w14_1 : FastRevData :=
  { B := 331130700433408226, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 62703, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 279, q1d := 163, q1t := 51, q1u := 24, q1w := 51, A1 := 127689, b00 := 75450660566400, b01 := 0, b02 := 69558323265024, b03 := 327455866858176, b04 := 0, c10 := 677628446695488, c11 := 16704740357783, c12 := 495450012508113, c13 := 2856669847103773, c14 := 580723101, m00 := 0, m01 := 149149450379, m02 := 2198197612417, m03 := 10850361973552, m04 := 1439190, m10 := 149149450379, m11 := -51422748324376, m12 := 0, m13 := 51273598873998, m14 := 15, m20 := 2198197612417, m21 := 0, m22 := -126446119307513, m23 := 62123960847549, m24 := 1334078, m30 := 10850361973552, m31 := 51273598873998, m32 := 62123960847549, m33 := -62123960847548, m34 := 5277412, m40 := 1439190, m41 := 15, m42 := 1334078, m43 := 5277412, m44 := 0, e0 := 141063355807949, e1 := 0, e2 := 0, e3 := 894295306514304, e4 := 112925929, EB := 9735468889889516, p0 := ⟨0, 81, 27483880742361, 59, 84907803341817, 48, 168981972525337, 42, 191670689132712, 39, 202628857578696, 39, 0, 36, 0, 31⟩, p1 := ⟨45339012372073, 25, 26324960441246, 18, 0, 15, 0, 13, 0, 12, 0, 12, 0, 11, 0, 10⟩, p2 := ⟨50739307988356, 12, 165763188420923, 8, 0, 7, 174562515914892, 6, 55881465974805, 5, 1148536326731621, 5, 0, 5, 0, 4⟩, p3 := ⟨0, 25, 0, 19, 298010619840492, 15, 660647448722022, 13, 986731486116874, 12, 111482817296189, 12, 0, 12, 0, 10⟩ }

private theorem hdata_w14_1 : mkFastRevData { moving_w14_1 with tight := false } = data_w14_1 := by decide +kernel

private theorem htight_w14_1 : mkFastRevData { moving_w14_1 with tight := true } = tight_w14_1 := by decide +kernel

private theorem guards_w14_1_ok : reverseGuardsBool moving_w14_1 = true := by decide +kernel

private theorem rev_w14_1_lo :
    checkBoxFuel data_w14_1 286017261969356024 23 0 data_w14_1.u1d 0 data_w14_1.u1t 0 (cutLevel moving_w14_1 - 1) 0 data_w14_1.u1w = true := by
  decide +kernel

private theorem rev_w14_1_hi :
    checkBoxFuel tight_w14_1 286017261969356024 23 0 tight_w14_1.u1d 0 tight_w14_1.u1t (cutLevel moving_w14_1) tight_w14_1.u1u 0 tight_w14_1.u1w = true := by
  decide +kernel

private theorem rev_w14_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w14_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w14_1 Xstar) Xstar ≤ 286017261969356024 :=
  reverse_check_cut (W := moving_w14_1) hdata_w14_1 htight_w14_1 rev_w14_1_lo rev_w14_1_hi hch hle

private def moving_w14_2 := movingWindow (reuseWindow win14) (55, 13, 6, 13) (55, 13, 6, 13)

private def data_w14_2 : FastRevData :=
  { B := 318903954607072351, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 62703, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 279, q1d := 163, q1t := 51, q1u := 24, q1w := 51, A1 := 127689, b00 := 75450660566400, b01 := 0, b02 := 69558323265024, b03 := 327455866858176, b04 := 0, c10 := 659536713979943, c11 := 34125399737459, c12 := 486462346932744, c13 := 3103417901041956, c14 := 142464039, m00 := 0, m01 := 304691020061, m02 := 1890927889479, m03 := 11736797643647, m04 := 301693, m10 := 304691020061, m11 := -63096268455702, m12 := 0, m13 := 62791577435642, m14 := 43, m20 := 1890927889479, m21 := 0, m22 := -150947678048053, m23 := 74528375079288, m24 := 299518, m30 := 11736797643647, m31 := 62791577435642, m32 := 74528375079288, m33 := -74528375079287, m34 := 1688189, m40 := 301693, m41 := 43, m42 := 299518, m43 := 1688189, m44 := 0, e0 := 135400972721137, e1 := 0, e2 := 0, e3 := 968654877651467, e4 := 28195378, EB := 9930618607957509, p0 := ⟨0, 81, 23718507480326, 59, 82919562662591, 48, 166123603030473, 42, 188309933543965, 39, 200563643993295, 39, 0, 36, 0, 31⟩, p1 := ⟨59229205201453, 25, 28114799656773, 18, 0, 15, 0, 13, 0, 12, 3134956598184, 12, 0, 11, 0, 10⟩, p2 := ⟨69856441933992, 12, 173341534912217, 8, 0, 7, 175248879895258, 6, 34451046808832, 5, 1265373772407453, 5, 0, 5, 0, 4⟩, p3 := ⟨0, 25, 0, 19, 353975254315923, 15, 716399794282837, 13, 1040722385797093, 12, 98947517254317, 12, 0, 12, 0, 10⟩ }

private def tight_w14_2 : FastRevData :=
  { B := 318903954607072351, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 62703, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 279, q1d := 163, q1t := 51, q1u := 24, q1w := 51, A1 := 127689, b00 := 75450660566400, b01 := 0, b02 := 69558323265024, b03 := 327455866858176, b04 := 0, c10 := 659536713979943, c11 := 34125399737459, c12 := 486462346932744, c13 := 3103417901041956, c14 := 142464039, m00 := 0, m01 := 304691020061, m02 := 1877887962018, m03 := 10491382297168, m04 := 265748, m10 := 304691020061, m11 := -63851056531456, m12 := 0, m13 := 63546365511396, m14 := 43, m20 := 1877887962018, m21 := 0, m22 := -149953383579142, m23 := 74037747808563, m24 := 297022, m30 := 10491382297168, m31 := 63546365511396, m32 := 74037747808563, m33 := -74037747808562, m34 := 1566114, m40 := 265748, m41 := 43, m42 := 297022, m43 := 1566114, m44 := 0, e0 := 135400972721137, e1 := 0, e2 := 0, e3 := 968654877651467, e4 := 28195378, EB := 9930618607957509, p0 := ⟨0, 81, 23718507480326, 59, 82919562662591, 48, 166123603030473, 42, 188309933543965, 39, 200563643993295, 39, 0, 36, 0, 31⟩, p1 := ⟨59229205201453, 25, 28114799656773, 18, 0, 15, 0, 13, 0, 12, 3134956598184, 12, 0, 11, 0, 10⟩, p2 := ⟨69856441933992, 12, 173341534912217, 8, 0, 7, 175248879895258, 6, 34451046808832, 5, 1265373772407453, 5, 0, 5, 0, 4⟩, p3 := ⟨0, 25, 0, 19, 353975254315923, 15, 716399794282837, 13, 1040722385797093, 12, 98947517254317, 12, 0, 12, 0, 10⟩ }

private theorem hdata_w14_2 : mkFastRevData { moving_w14_2 with tight := false } = data_w14_2 := by decide +kernel

private theorem htight_w14_2 : mkFastRevData { moving_w14_2 with tight := true } = tight_w14_2 := by decide +kernel

private theorem guards_w14_2_ok : reverseGuardsBool moving_w14_2 = true := by decide +kernel

private theorem rev_w14_2_lo :
    checkBoxFuel data_w14_2 261344888474292954 23 0 data_w14_2.u1d 0 data_w14_2.u1t 0 (cutLevel moving_w14_2 - 1) 0 data_w14_2.u1w = true := by
  decide +kernel

private theorem rev_w14_2_hi :
    checkBoxFuel tight_w14_2 261344888474292954 23 0 tight_w14_2.u1d 0 tight_w14_2.u1t (cutLevel moving_w14_2) tight_w14_2.u1u 0 tight_w14_2.u1w = true := by
  decide +kernel

private theorem rev_w14_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w14_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w14_2 Xstar) Xstar ≤ 261344888474292954 :=
  reverse_check_cut (W := moving_w14_2) hdata_w14_2 htight_w14_2 rev_w14_2_lo rev_w14_2_hi hch hle

private def moving_w14_3 := movingWindow (reuseWindow win14) (47, 11, 5, 11) (47, 11, 5, 11)

private def data_w14_3 : FastRevData :=
  { B := 303905774535639860, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 62703, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 279, q1d := 163, q1t := 51, q1u := 24, q1w := 51, A1 := 127689, b00 := 75450660566400, b01 := 0, b02 := 69558323265024, b03 := 327455866858176, b04 := 0, c10 := 631350958015027, c11 := 34125398971325, c12 := 474336497844830, c13 := 2949978261351441, c14 := 118258686, m00 := 0, m01 := 304691020061, m02 := 1886240333856, m03 := 11186472323488, m04 := 249509, m10 := 304691020061, m11 := -59823027812944, m12 := 0, m13 := 59518336792884, m14 := 37, m20 := 1886240333856, m21 := 0, m22 := -143295858566597, m23 := 70704809116372, m24 := 271473, m30 := 11186472323488, m31 := 59518336792884, m32 := 70704809116372, m33 := -70704809116371, m34 := 1393561, m40 := 249509, m41 := 37, m42 := 271473, m43 := 1393561, m44 := 0, e0 := 132207413960447, e1 := 0, e2 := 0, e3 := 934146673889514, e4 := 23752703, EB := 9630695591775472, p0 := ⟨0, 81, 18289739601034, 59, 79577289776179, 48, 160894605893439, 42, 182917825621053, 39, 194628328388945, 39, 0, 36, 0, 31⟩, p1 := ⟨56001866719228, 25, 28044564335769, 18, 0, 15, 0, 13, 0, 12, 3137499737818, 12, 0, 11, 0, 10⟩, p2 := ⟨62618402082660, 12, 169288989306134, 8, 0, 7, 171065289551935, 6, 37844320078379, 5, 1225338413422627, 5, 0, 5, 0, 4⟩, p3 := ⟨0, 25, 0, 19, 315783631995502, 15, 687458415185513, 13, 1005144088570595, 12, 97752507065960, 12, 0, 12, 0, 10⟩ }

private def tight_w14_3 : FastRevData :=
  { B := 303905774535639860, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 62703, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 31, u9t := 10, u9u := 4, u9w := 10, u9a := 279, q1d := 163, q1t := 51, q1u := 24, q1w := 51, A1 := 127689, b00 := 75450660566400, b01 := 0, b02 := 69558323265024, b03 := 327455866858176, b04 := 0, c10 := 631350958015027, c11 := 34125398971325, c12 := 474336497844830, c13 := 2949978261351441, c14 := 118258686, m00 := 0, m01 := 304691020061, m02 := 1873285634679, m03 := 9946660736686, m04 := 219233, m10 := 304691020061, m11 := -60586754204989, m12 := 0, m13 := 60282063184929, m14 := 37, m20 := 1873285634679, m21 := 0, m22 := -142330733477905, m23 := 70228723921614, m24 := 269219, m30 := 9946660736686, m31 := 60282063184929, m32 := 70228723921614, m33 := -70228723921613, m34 := 1289687, m40 := 219233, m41 := 37, m42 := 269219, m43 := 1289687, m44 := 0, e0 := 132207413960447, e1 := 0, e2 := 0, e3 := 934146673889514, e4 := 23752703, EB := 9630695591775472, p0 := ⟨0, 81, 18289739601034, 59, 79577289776179, 48, 160894605893439, 42, 182917825621053, 39, 194628328388945, 39, 0, 36, 0, 31⟩, p1 := ⟨56001866719228, 25, 28044564335769, 18, 0, 15, 0, 13, 0, 12, 3137499737818, 12, 0, 11, 0, 10⟩, p2 := ⟨62618402082660, 12, 169288989306134, 8, 0, 7, 171065289551935, 6, 37844320078379, 5, 1225338413422627, 5, 0, 5, 0, 4⟩, p3 := ⟨0, 25, 0, 19, 315783631995502, 15, 687458415185513, 13, 1005144088570595, 12, 97752507065960, 12, 0, 12, 0, 10⟩ }

private theorem hdata_w14_3 : mkFastRevData { moving_w14_3 with tight := false } = data_w14_3 := by decide +kernel

private theorem htight_w14_3 : mkFastRevData { moving_w14_3 with tight := true } = tight_w14_3 := by decide +kernel

private theorem guards_w14_3_ok : reverseGuardsBool moving_w14_3 = true := by decide +kernel

private theorem rev_w14_3_lo :
    checkBoxFuel data_w14_3 250231645451114586 23 0 data_w14_3.u1d 0 data_w14_3.u1t 0 (cutLevel moving_w14_3 - 1) 0 data_w14_3.u1w = true := by
  decide +kernel

private theorem rev_w14_3_hi :
    checkBoxFuel tight_w14_3 250231645451114586 23 0 tight_w14_3.u1d 0 tight_w14_3.u1t (cutLevel moving_w14_3) tight_w14_3.u1u 0 tight_w14_3.u1w = true := by
  decide +kernel

private theorem rev_w14_3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w14_3.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w14_3 Xstar) Xstar ≤ 250231645451114586 :=
  reverse_check_cut (W := moving_w14_3) hdata_w14_3 htight_w14_3 rev_w14_3_lo rev_w14_3_hi hch hle

theorem price_w14 : AdaptiveCover win14 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (53, 16, 7, 16) at h₀
  change leCap4 (addCap4 s₁ m₁) (139, 45, 21, 45) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 83
  · by_cases hc : s₀.1 ≤ 22
    · left
      refine ⟨(53, 16, 7, 16), (139, 45, 21, 45), (22, 16, 7, 16), (83, 45, 21, 45),
        287484025297204510, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w14_0_ok, fun hch hle => rev_w14_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (53, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (139, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(30, 16, 7, 16), (139, 45, 21, 45), (53, 16, 7, 16), (83, 45, 21, 45),
        286017261969356024, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w14_1_ok, fun hch hle => rev_w14_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (30, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (139, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 31
  · by_cases hc : s₀.1 ≤ 22
    · left
      refine ⟨(53, 16, 7, 16), (139, 45, 21, 45), (22, 16, 7, 16), (139, 31, 15, 31),
        287484025297204510, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w14_0_ok, fun hch hle => rev_w14_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (53, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (139, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(30, 16, 7, 16), (139, 45, 21, 45), (53, 16, 7, 16), (139, 31, 15, 31),
        286017261969356024, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w14_1_ok, fun hch hle => rev_w14_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (30, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (139, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 91
  · right
    refine ⟨(55, 13, 6, 13), (55, 13, 6, 13), (0, 0, 0, 0), (91, 45, 21, 45),
      261344888474292954, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w14_2_ok, fun hch hle => rev_w14_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (55, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (55, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 33
  · right
    refine ⟨(55, 13, 6, 13), (55, 13, 6, 13), (0, 0, 0, 0), (139, 33, 16, 33),
      261344888474292954, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w14_2_ok, fun hch hle => rev_w14_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (55, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (55, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(47, 11, 5, 11), (47, 11, 5, 11), (0, 0, 0, 0), (139, 45, 21, 45),
    250231645451114586, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w14_3_ok, fun hch hle => rev_w14_3_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (47, 11, 5, 11)
    simp only [leCap4]; omega
  · change leCap4 m₁ (47, 11, 5, 11)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
