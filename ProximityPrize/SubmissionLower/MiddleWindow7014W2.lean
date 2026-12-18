import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win2)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w2_0 := movingWindow win2 (95, 29, 13, 29) (165, 53, 25, 53)

private def data_w2_0 : FastRevData :=
  { B := 349399586755933788, u0d := 145, u0t := 46, u0u := 22, u0w := 46, u0a := 7946, u1d := 76, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 2, u9w := 7, u9a := 56, q1d := 152, q1t := 48, q1u := 22, q1w := 48, A1 := 46674, b00 := 73957928825088, b01 := 0, b02 := 34177527714624, b03 := 338973840448320, b04 := 0, c10 := 699410797777979, c11 := 19721821880158, c12 := 629299923112341, c13 := 3095776833317247, c14 := 1316561033, m00 := 0, m01 := 189632872625, m02 := 2439603474926, m03 := 13259993515663, m04 := 3373499, m10 := 189632872625, m11 := -64930703022031, m12 := 0, m13 := 64741070149407, m14 := 67, m20 := 2439603474926, m21 := 0, m22 := -158441730805063, m23 := 78001063665069, m24 := 3154149, m30 := 13259993515663, m31 := 64741070149407, m32 := 78001063665069, m33 := -78001063665068, m34 := 15299890, m40 := 3373499, m41 := 67, m42 := 3154149, m43 := 15299890, m44 := 0, e0 := 0, e1 := 0, e2 := 190227247574451, e3 := 0, e4 := 0, EB := 11629429869776602, p0 := ⟨0, 76, 31857102905653, 53, 171478490102043, 44, 142312051359145, 41, 53604361924746, 38, 0, 32, 0, 23, 0, 22⟩, p1 := ⟨57834721265049, 24, 0, 17, 0, 14, 0, 13, 11691107298591, 12, 0, 11, 0, 7, 77020263492358, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 648651637426677, 6, 0, 5, 0, 5, 156010033233042, 3, 0, 2⟩, p3 := ⟨0, 24, 171248179877647, 17, 772486272397217, 14, 365532481690167, 13, 85835207560504, 12, 0, 11, 0, 7, 0, 7⟩ }

private def tight_w2_0 : FastRevData :=
  { B := 349399586755933788, u0d := 145, u0t := 46, u0u := 22, u0w := 46, u0a := 7946, u1d := 76, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 2, u9w := 7, u9a := 56, q1d := 152, q1t := 48, q1u := 22, q1w := 48, A1 := 46674, b00 := 73957928825088, b01 := 0, b02 := 34177527714624, b03 := 338973840448320, b04 := 0, c10 := 699410797777979, c11 := 19721821880158, c12 := 629299923112341, c13 := 3095776833317247, c14 := 1316561033, m00 := 0, m01 := 189632872625, m02 := 2435630129368, m03 := 12919874454013, m04 := 3252088, m10 := 189632872625, m11 := -65127781643569, m12 := 0, m13 := 64938148770945, m14 := 67, m20 := 2435630129368, m21 := 0, m22 := -158151676579280, m23 := 77858023224957, m24 := 3145344, m30 := 12919874454013, m31 := 64938148770945, m32 := 77858023224957, m33 := -77858023224956, m34 := 15005327, m40 := 3252088, m41 := 67, m42 := 3145344, m43 := 15005327, m44 := 0, e0 := 0, e1 := 0, e2 := 190227247574451, e3 := 0, e4 := 0, EB := 11629429869776602, p0 := ⟨0, 76, 31857102905653, 53, 171478490102043, 44, 142312051359145, 41, 53604361924746, 38, 0, 32, 0, 23, 0, 22⟩, p1 := ⟨57834721265049, 24, 0, 17, 0, 14, 0, 13, 11691107298591, 12, 0, 11, 0, 7, 77020263492358, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 648651637426677, 6, 0, 5, 0, 5, 156010033233042, 3, 0, 2⟩, p3 := ⟨0, 24, 171248179877647, 17, 772486272397217, 14, 365532481690167, 13, 85835207560504, 12, 0, 11, 0, 7, 0, 7⟩ }

private theorem hdata_w2_0 : mkFastRevData { moving_w2_0 with tight := false } = data_w2_0 := by decide +kernel

private theorem htight_w2_0 : mkFastRevData { moving_w2_0 with tight := true } = tight_w2_0 := by decide +kernel

private theorem guards_w2_0_ok : reverseGuardsBool moving_w2_0 = true := by decide +kernel

private theorem rev_w2_0_lo :
    checkBoxFuel data_w2_0 308545223080219795 23 0 data_w2_0.u1d 0 data_w2_0.u1t 0 (cutLevel moving_w2_0 - 1) 0 data_w2_0.u1w = true := by
  decide +kernel

private theorem rev_w2_0_hi :
    checkBoxFuel tight_w2_0 308545223080219795 23 0 tight_w2_0.u1d 0 tight_w2_0.u1t (cutLevel moving_w2_0) tight_w2_0.u1u 0 tight_w2_0.u1w = true := by
  decide +kernel

private theorem rev_w2_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w2_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w2_0 Xstar) Xstar ≤ 308545223080219795 :=
  reverse_check_cut (W := moving_w2_0) hdata_w2_0 htight_w2_0 rev_w2_0_lo rev_w2_0_hi hch hle

private def moving_w2_1 := movingWindow win2 (66, 29, 13, 29) (165, 53, 25, 53)

private def data_w2_1 : FastRevData :=
  { B := 329517187550409338, u0d := 145, u0t := 46, u0u := 22, u0w := 46, u0a := 7946, u1d := 76, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 2, u9w := 7, u9a := 56, q1d := 152, q1t := 48, q1u := 22, q1w := 48, A1 := 46674, b00 := 73957928825088, b01 := 0, b02 := 34177527714624, b03 := 338973840448320, b04 := 0, c10 := 696512283292619, c11 := 19721820526612, c12 := 579395028403804, c13 := 2821905436251028, c14 := 1135403023, m00 := 0, m01 := 189632872625, m02 := 2430567565528, m03 := 13203770079409, m04 := 3352084, m10 := 189632872625, m11 := -52811295974087, m12 := 0, m13 := 52621663101463, m14 := 38, m20 := 2430567565528, m21 := 0, m22 := -134081433927269, m23 := 65825433180872, m24 := 2560573, m30 := 13203770079409, m31 := 52621663101463, m32 := 65825433180872, m33 := -65825433180871, m34 := 11865665, m40 := 3352084, m41 := 38, m42 := 2560573, m43 := 11865665, m44 := 0, e0 := 0, e1 := 0, e2 := 184465043572494, e3 := 0, e4 := 0, EB := 11174140692907555, p0 := ⟨0, 76, 32008156106003, 53, 170713598454560, 44, 141625936656780, 41, 53375152300805, 38, 0, 32, 0, 23, 0, 22⟩, p1 := ⟨45878309440805, 24, 0, 17, 0, 14, 0, 13, 11600676828966, 12, 0, 11, 0, 7, 65041869918295, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 587002566049758, 6, 0, 5, 0, 5, 121092678632230, 3, 0, 2⟩, p3 := ⟨0, 24, 115803480969582, 17, 697479386107732, 14, 362280218331194, 13, 62004587412896, 12, 0, 11, 0, 7, 0, 7⟩ }

private def tight_w2_1 : FastRevData :=
  { B := 329517187550409338, u0d := 145, u0t := 46, u0u := 22, u0w := 46, u0a := 7946, u1d := 76, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 2, u9w := 7, u9a := 56, q1d := 152, q1t := 48, q1u := 22, q1w := 48, A1 := 46674, b00 := 73957928825088, b01 := 0, b02 := 34177527714624, b03 := 338973840448320, b04 := 0, c10 := 696512283292619, c11 := 19721820526612, c12 := 579395028403804, c13 := 2821905436251028, c14 := 1135403023, m00 := 0, m01 := 189632872625, m02 := 2426640243277, m03 := 12865935137471, m04 := 3231491, m10 := 189632872625, m11 := -53020402020018, m12 := 0, m13 := 52830769147394, m14 := 38, m20 := 2426640243277, m21 := 0, m22 := -133820048813005, m23 := 65696704284865, m24 := 2553463, m30 := 12865935137471, m31 := 52830769147394, m32 := 65696704284865, m33 := -65696704284864, m34 := 11675232, m40 := 3231491, m41 := 38, m42 := 2553463, m43 := 11675232, m44 := 0, e0 := 0, e1 := 0, e2 := 184465043572494, e3 := 0, e4 := 0, EB := 11174140692907555, p0 := ⟨0, 76, 32008156106003, 53, 170713598454560, 44, 141625936656780, 41, 53375152300805, 38, 0, 32, 0, 23, 0, 22⟩, p1 := ⟨45878309440805, 24, 0, 17, 0, 14, 0, 13, 11600676828966, 12, 0, 11, 0, 7, 65041869918295, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 587002566049758, 6, 0, 5, 0, 5, 121092678632230, 3, 0, 2⟩, p3 := ⟨0, 24, 115803480969582, 17, 697479386107732, 14, 362280218331194, 13, 62004587412896, 12, 0, 11, 0, 7, 0, 7⟩ }

private theorem hdata_w2_1 : mkFastRevData { moving_w2_1 with tight := false } = data_w2_1 := by decide +kernel

private theorem htight_w2_1 : mkFastRevData { moving_w2_1 with tight := true } = tight_w2_1 := by decide +kernel

private theorem guards_w2_1_ok : reverseGuardsBool moving_w2_1 = true := by decide +kernel

private theorem rev_w2_1_lo :
    checkBoxFuel data_w2_1 300241757159596400 23 0 data_w2_1.u1d 0 data_w2_1.u1t 0 (cutLevel moving_w2_1 - 1) 0 data_w2_1.u1w = true := by
  decide +kernel

private theorem rev_w2_1_hi :
    checkBoxFuel tight_w2_1 300241757159596400 23 0 tight_w2_1.u1d 0 tight_w2_1.u1t (cutLevel moving_w2_1) tight_w2_1.u1u 0 tight_w2_1.u1w = true := by
  decide +kernel

private theorem rev_w2_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w2_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w2_1 Xstar) Xstar ≤ 300241757159596400 :=
  reverse_check_cut (W := moving_w2_1) hdata_w2_1 htight_w2_1 rev_w2_1_lo rev_w2_1_hi hch hle

private def moving_w2_2 := movingWindow (reuseWindow win2) (96, 24, 12, 24) (96, 24, 12, 24)

private def data_w2_2 : FastRevData :=
  { B := 297686181184490890, u0d := 145, u0t := 46, u0u := 22, u0w := 46, u0a := 7946, u1d := 76, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 2, u9w := 7, u9a := 56, q1d := 152, q1t := 48, q1u := 22, q1w := 48, A1 := 46674, b00 := 73957928825088, b01 := 0, b02 := 34177527714624, b03 := 338973840448320, b04 := 0, c10 := 644601784556831, c11 := 31909462962682, c12 := 442963898534608, c13 := 3079390729281656, c14 := 211353656, m00 := 0, m01 := 306821726495, m02 := 946249791122, m03 := 12688209280823, m04 := 488512, m10 := 306821726495, m11 := -67604405107892, m12 := 0, m13 := 67297583381398, m14 := 73, m20 := 946249791122, m21 := 0, m22 := -160917835115563, m23 := 79985792662221, m24 := 176866, m30 := 12688209280823, m31 := 67297583381398, m32 := 79985792662221, m33 := -79985792662220, m34 := 2775111, m40 := 488512, m41 := 73, m42 := 176866, m43 := 2775111, m44 := 0, e0 := 0, e1 := 0, e2 := 145295156145544, e3 := 0, e4 := 0, EB := 10895877256675071, p0 := ⟨0, 76, 21288830532492, 53, 157827162775759, 44, 138338927516209, 41, 47669188364018, 38, 0, 32, 0, 23, 0, 22⟩, p1 := ⟨60859807845800, 24, 0, 17, 0, 14, 0, 13, 16851515534030, 12, 0, 11, 0, 7, 79151018326984, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 554708529552366, 6, 0, 5, 0, 5, 193274032422577, 3, 0, 2⟩, p3 := ⟨0, 24, 172773380014794, 17, 774975236165518, 14, 353852900852723, 13, 93177442409782, 12, 0, 11, 0, 7, 0, 7⟩ }

private def tight_w2_2 : FastRevData :=
  { B := 297686181184490890, u0d := 145, u0t := 46, u0u := 22, u0w := 46, u0a := 7946, u1d := 76, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 2, u9w := 7, u9a := 56, q1d := 152, q1t := 48, q1u := 22, q1w := 48, A1 := 46674, b00 := 73957928825088, b01 := 0, b02 := 34177527714624, b03 := 338973840448320, b04 := 0, c10 := 644601784556831, c11 := 31909462962682, c12 := 442963898534608, c13 := 3079390729281656, c14 := 211353656, m00 := 0, m01 := 306821726495, m02 := 943621350830, m03 := 12349575147392, m04 := 470358, m10 := 306821726495, m11 := -67798913098640, m12 := 0, m13 := 67492091372146, m14 := 73, m20 := 943621350830, m21 := 0, m22 := -160626954389902, m23 := 79841666519537, m24 := 176375, m30 := 12349575147392, m31 := 67492091372146, m32 := 79841666519537, m33 := -79841666519536, m34 := 2717010, m40 := 470358, m41 := 73, m42 := 176375, m43 := 2717010, m44 := 0, e0 := 0, e1 := 0, e2 := 145295156145544, e3 := 0, e4 := 0, EB := 10895877256675071, p0 := ⟨0, 76, 21288830532492, 53, 157827162775759, 44, 138338927516209, 41, 47669188364018, 38, 0, 32, 0, 23, 0, 22⟩, p1 := ⟨60859807845800, 24, 0, 17, 0, 14, 0, 13, 16851515534030, 12, 0, 11, 0, 7, 79151018326984, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 554708529552366, 6, 0, 5, 0, 5, 193274032422577, 3, 0, 2⟩, p3 := ⟨0, 24, 172773380014794, 17, 774975236165518, 14, 353852900852723, 13, 93177442409782, 12, 0, 11, 0, 7, 0, 7⟩ }

private theorem hdata_w2_2 : mkFastRevData { moving_w2_2 with tight := false } = data_w2_2 := by decide +kernel

private theorem htight_w2_2 : mkFastRevData { moving_w2_2 with tight := true } = tight_w2_2 := by decide +kernel

private theorem guards_w2_2_ok : reverseGuardsBool moving_w2_2 = true := by decide +kernel

private theorem rev_w2_2_lo :
    checkBoxFuel data_w2_2 259489263714605195 23 0 data_w2_2.u1d 0 data_w2_2.u1t 0 (cutLevel moving_w2_2 - 1) 0 data_w2_2.u1w = true := by
  decide +kernel

private theorem rev_w2_2_hi :
    checkBoxFuel tight_w2_2 259489263714605195 23 0 tight_w2_2.u1d 0 tight_w2_2.u1t (cutLevel moving_w2_2) tight_w2_2.u1u 0 tight_w2_2.u1w = true := by
  decide +kernel

private theorem rev_w2_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w2_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w2_2 Xstar) Xstar ≤ 259489263714605195 :=
  reverse_check_cut (W := moving_w2_2) hdata_w2_2 htight_w2_2 rev_w2_2_lo rev_w2_2_hi hch hle

private def moving_w2_3 := movingWindow (reuseWindow win2) (52, 12, 6, 12) (52, 12, 6, 12)

private def data_w2_3 : FastRevData :=
  { B := 220110607571891747, u0d := 145, u0t := 46, u0u := 22, u0w := 46, u0a := 7946, u1d := 76, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 2, u9w := 7, u9a := 56, q1d := 152, q1t := 48, q1u := 22, q1w := 48, A1 := 46674, b00 := 73957928825088, b01 := 0, b02 := 34177527714624, b03 := 338973840448320, b04 := 0, c10 := 496374244113360, c11 := 31909461469114, c12 := 363091234986170, c13 := 2330797494882727, c14 := 96232863, m00 := 0, m01 := 306821726495, m02 := 930663242464, m03 := 9607544940144, m04 := 215383, m10 := 306821726495, m11 := -51224418614390, m12 := 0, m13 := 50917596887896, m14 := 41, m20 := 930663242464, m21 := 0, m22 := -121980946898540, m23 := 60525141828039, m24 := 95260, m30 := 9607544940144, m31 := 50917596887896, m32 := 60525141828039, m33 := -60525141828038, m34 := 1279104, m40 := 215383, m41 := 41, m42 := 95260, m43 := 1279104, m44 := 0, e0 := 0, e1 := 0, e2 := 136747075464152, e3 := 0, e4 := 0, EB := 9063034701472974, p0 := ⟨0, 76, 0, 53, 122930170030910, 44, 112559076133515, 41, 38384555504990, 38, 0, 32, 0, 23, 0, 22⟩, p1 := ⟨44797712160337, 24, 0, 17, 0, 14, 0, 13, 16655490718346, 12, 0, 11, 0, 7, 63312489379699, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 455378710045784, 6, 0, 5, 0, 5, 141710436670108, 3, 0, 2⟩, p3 := ⟨0, 24, 40644584358510, 17, 600608549319449, 14, 287480471932588, 13, 73014847102684, 12, 0, 11, 0, 7, 0, 7⟩ }

private def tight_w2_3 : FastRevData :=
  { B := 220110607571891747, u0d := 145, u0t := 46, u0u := 22, u0w := 46, u0a := 7946, u1d := 76, u1t := 24, u1u := 11, u1w := 24, u9d := 22, u9t := 7, u9u := 2, u9w := 7, u9a := 56, q1d := 152, q1t := 48, q1u := 22, q1w := 48, A1 := 46674, b00 := 73957928825088, b01 := 0, b02 := 34177527714624, b03 := 338973840448320, b04 := 0, c10 := 496374244113360, c11 := 31909461469114, c12 := 363091234986170, c13 := 2330797494882727, c14 := 96232863, m00 := 0, m01 := 306821726495, m02 := 928106393931, m03 := 9277295565335, m04 := 206531, m10 := 306821726495, m11 := -51430660835339, m12 := 0, m13 := 51123839108845, m14 := 41, m20 := 928106393931, m21 := 0, m22 := -121730375742288, m23 := 60401134674180, m24 := 94999, m30 := 9277295565335, m31 := 51123839108845, m32 := 60401134674180, m33 := -60401134674179, m34 := 1248055, m40 := 206531, m41 := 41, m42 := 94999, m43 := 1248055, m44 := 0, e0 := 0, e1 := 0, e2 := 136747075464152, e3 := 0, e4 := 0, EB := 9063034701472974, p0 := ⟨0, 76, 0, 53, 122930170030910, 44, 112559076133515, 41, 38384555504990, 38, 0, 32, 0, 23, 0, 22⟩, p1 := ⟨44797712160337, 24, 0, 17, 0, 14, 0, 13, 16655490718346, 12, 0, 11, 0, 7, 63312489379699, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 455378710045784, 6, 0, 5, 0, 5, 141710436670108, 3, 0, 2⟩, p3 := ⟨0, 24, 40644584358510, 17, 600608549319449, 14, 287480471932588, 13, 73014847102684, 12, 0, 11, 0, 7, 0, 7⟩ }

private theorem hdata_w2_3 : mkFastRevData { moving_w2_3 with tight := false } = data_w2_3 := by decide +kernel

private theorem htight_w2_3 : mkFastRevData { moving_w2_3 with tight := true } = tight_w2_3 := by decide +kernel

private theorem guards_w2_3_ok : reverseGuardsBool moving_w2_3 = true := by decide +kernel

private theorem rev_w2_3_lo :
    checkBoxFuel data_w2_3 235125152482895180 23 0 data_w2_3.u1d 0 data_w2_3.u1t 0 (cutLevel moving_w2_3 - 1) 0 data_w2_3.u1w = true := by
  decide +kernel

private theorem rev_w2_3_hi :
    checkBoxFuel tight_w2_3 235125152482895180 23 0 tight_w2_3.u1d 0 tight_w2_3.u1t (cutLevel moving_w2_3) tight_w2_3.u1u 0 tight_w2_3.u1w = true := by
  decide +kernel

private theorem rev_w2_3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w2_3.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w2_3 Xstar) Xstar ≤ 235125152482895180 :=
  reverse_check_cut (W := moving_w2_3) hdata_w2_3 htight_w2_3 rev_w2_3_lo rev_w2_3_hi hch hle

theorem price_w2 : AdaptiveCover win2 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (95, 29, 13, 29) at h₀
  change leCap4 (addCap4 s₁ m₁) (165, 53, 25, 53) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 68
  · by_cases hc : s₀.1 ≤ 28
    · left
      refine ⟨(95, 29, 13, 29), (165, 53, 25, 53), (29, 29, 13, 29), (68, 53, 25, 53),
        308545223080219795, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w2_0_ok, fun hch hle => rev_w2_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (95, 29, 13, 29)
        simp only [leCap4]; omega
      · change leCap4 m₁ (165, 53, 25, 53)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(66, 29, 13, 29), (165, 53, 25, 53), (95, 29, 13, 29), (68, 53, 25, 53),
        300241757159596400, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w2_1_ok, fun hch hle => rev_w2_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (66, 29, 13, 29)
        simp only [leCap4]; omega
      · change leCap4 m₁ (165, 53, 25, 53)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 28
  · by_cases hc : s₀.1 ≤ 28
    · left
      refine ⟨(95, 29, 13, 29), (165, 53, 25, 53), (29, 29, 13, 29), (165, 28, 14, 28),
        308545223080219795, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w2_0_ok, fun hch hle => rev_w2_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (95, 29, 13, 29)
        simp only [leCap4]; omega
      · change leCap4 m₁ (165, 53, 25, 53)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(66, 29, 13, 29), (165, 53, 25, 53), (95, 29, 13, 29), (165, 28, 14, 28),
        300241757159596400, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w2_1_ok, fun hch hle => rev_w2_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (66, 29, 13, 29)
        simp only [leCap4]; omega
      · change leCap4 m₁ (165, 53, 25, 53)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 112
  · right
    refine ⟨(96, 24, 12, 24), (96, 24, 12, 24), (0, 0, 0, 0), (112, 53, 25, 53),
      259489263714605195, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w2_2_ok, fun hch hle => rev_w2_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (96, 24, 12, 24)
      simp only [leCap4]; omega
    · change leCap4 m₁ (96, 24, 12, 24)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 40
  · right
    refine ⟨(96, 24, 12, 24), (96, 24, 12, 24), (0, 0, 0, 0), (165, 40, 20, 40),
      259489263714605195, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w2_2_ok, fun hch hle => rev_w2_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (96, 24, 12, 24)
      simp only [leCap4]; omega
    · change leCap4 m₁ (96, 24, 12, 24)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(52, 12, 6, 12), (52, 12, 6, 12), (0, 0, 0, 0), (165, 53, 25, 53),
    235125152482895180, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w2_3_ok, fun hch hle => rev_w2_3_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (52, 12, 6, 12)
    simp only [leCap4]; omega
  · change leCap4 m₁ (52, 12, 6, 12)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
