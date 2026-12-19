import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win2)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- 70.20 middle-window cover for win2 [1101, 1250] using
5-bucket Tier-B2 reverse cofactor stripping across stages 3..9 and
separate static/moving degree budgets. -/

private def moving_w2_0 := movingWindow win2 (95, 29, 13, 29) (186, 60, 29, 60)

private theorem guards_w2_0_ok : reverseGuardsBool moving_w2_0 = true := by decide +kernel

private def data_w2_0_n0 : FastRevData :=
  { B := 356526336186433720, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 13037, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 2, u9w := 7, u9a := 60, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 14133, b00 := 76479221853216, b01 := 0, b02 := 86494358048280, b03 := 325036692876168, b04 := 0, c10 := 674922211358294, c11 := 20552795209169, c12 := 702397695022089, c13 := 2926515996299546, c14 := 1387908461, m00 := 0, m01 := 193894285493, m02 := 2533840765599, m03 := 12441378462999, m04 := 3491817, m10 := 193894285493, m11 := -60821143140156, m12 := 0, m13 := 60627248854664, m14 := 67, m20 := 2533840765599, m21 := 0, m22 := -148671095400922, m23 := 73068627317662, m24 := 3802209, m30 := 12441378462999, m31 := 60627248854664, m32 := 73068627317662, m33 := -73068627317661, m34 := 15571941, m40 := 3491817, m41 := 67, m42 := 3802209, m43 := 15571941, m44 := 0, e0 := 0, e1 := 0, e2 := 79045999468865, e3 := 0, e4 := 0, EB := 10577860076592054, EB2 := 3690216258610696, p0 := ⟨0, 77, 16960141755635, 53, 158975799910180, 44, 132426520097239, 41, 49364441039252, 38, 0, 32, 0, 24, 0, 23⟩, p1 := ⟨387789037440, 24, 2714518646718, 17, 3102308534522, 14, 3877885704299, 13, 55185031779567, 12, 0, 11, 0, 7, 71073499907875, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 424067442516472, 6, 0, 5, 0, 5, 246511541020195, 3, 0, 2⟩, p3 := ⟨0, 24, 169029879852421, 17, 717930048582978, 14, 339040223803003, 13, 78223430920515, 12, 0, 11, 0, 7, 0, 7⟩ }

private def tight_w2_0_n0 : FastRevData :=
  { B := 356526336186433720, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 13037, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 2, u9w := 7, u9a := 60, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 14133, b00 := 76479221853216, b01 := 0, b02 := 86494358048280, b03 := 325036692876168, b04 := 0, c10 := 674922211358294, c11 := 20552795209169, c12 := 702397695022089, c13 := 2926515996299546, c14 := 1387908461, m00 := 0, m01 := 193894285493, m02 := 2528799507911, m03 := 12143440133606, m04 := 3367717, m10 := 193894285493, m11 := -60992662238282, m12 := 0, m13 := 60798767952790, m14 := 67, m20 := 2528799507911, m21 := 0, m22 := -148413215680699, m23 := 72942208086395, m24 := 3791578, m30 := 12143440133606, m31 := 60798767952790, m32 := 72942208086395, m33 := -72942208086394, m34 := 15271460, m40 := 3367717, m41 := 67, m42 := 3791578, m43 := 15271460, m44 := 0, e0 := 0, e1 := 0, e2 := 79045999468865, e3 := 0, e4 := 0, EB := 10577860076592054, EB2 := 3690216258610696, p0 := ⟨0, 77, 16960141755635, 53, 158975799910180, 44, 132426520097239, 41, 49364441039252, 38, 0, 32, 0, 24, 0, 23⟩, p1 := ⟨387789037440, 24, 2714518646718, 17, 3102308534522, 14, 3877885704299, 13, 55185031779567, 12, 0, 11, 0, 7, 71073499907875, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 424067442516472, 6, 0, 5, 0, 5, 246511541020195, 3, 0, 2⟩, p3 := ⟨0, 24, 169029879852421, 17, 717930048582978, 14, 339040223803003, 13, 78223430920515, 12, 0, 11, 0, 7, 0, 7⟩ }

private theorem hdata_w2_0_n0 : mkFastRevDataN2 { moving_w2_0 with tight := false } 0 = data_w2_0_n0 := by decide +kernel

private theorem htight_w2_0_n0 : mkFastRevDataN2 { moving_w2_0 with tight := true } 0 = tight_w2_0_n0 := by decide +kernel

private theorem rev_w2_0_n0_lo :
    checkBoxFuel data_w2_0_n0 318558826946791217 23 0 data_w2_0_n0.u1d 0 data_w2_0_n0.u1t 0 (cutLevel moving_w2_0 - 1) 0 data_w2_0_n0.u1w = true := by
  decide +kernel

private theorem rev_w2_0_n0_hi :
    checkBoxFuel tight_w2_0_n0 318558826946791217 23 0 tight_w2_0_n0.u1d 0 tight_w2_0_n0.u1t (max 0 (cutLevel moving_w2_0)) tight_w2_0_n0.u1u 0 tight_w2_0_n0.u1w = true := by
  decide +kernel

private theorem rev_w2_0_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w2_0) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w2_0.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w2_0 Xstar) n2 Xstar ≤ 318558826946791217 := by
  have hmax : maxN2 moving_w2_0 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w2_0) (n2 := 0) hdata_w2_0_n0 htight_w2_0_n0 rev_w2_0_n0_lo rev_w2_0_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w2_1 := movingWindow win2 (95, 29, 13, 29) (116, 31, 15, 31)

private theorem guards_w2_1_ok : reverseGuardsBool moving_w2_1 = true := by decide +kernel

private def data_w2_1_n0 : FastRevData :=
  { B := 306448146850305507, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 13037, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 2, u9w := 7, u9a := 60, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 14133, b00 := 76479221853216, b01 := 0, b02 := 86494358048280, b03 := 325036692876168, b04 := 0, c10 := 670141263403160, c11 := 20552795209169, c12 := 745064908341759, c13 := 2898972287219335, c14 := 1289545914, m00 := 0, m01 := 193894285493, m02 := 2857708143563, m03 := 12198477929526, m04 := 3215575, m10 := 193894285493, m11 := -60983076829138, m12 := 0, m13 := 60789182543646, m14 := 67, m20 := 2857708143563, m21 := 0, m22 := -148833029089904, m23 := 72987660473171, m24 := 3638498, m30 := 12198477929526, m31 := 60789182543646, m32 := 72987660473171, m33 := -72987660473170, m34 := 14511872, m40 := 3215575, m41 := 67, m42 := 3638498, m43 := 14511872, m44 := 0, e0 := 0, e1 := 0, e2 := 84505777303180, e3 := 0, e4 := 0, EB := 10528168092747943, EB2 := 3658711274193548, p0 := ⟨0, 77, 16639970280625, 53, 158490101129774, 44, 130483329308331, 41, 49607291046504, 38, 0, 32, 0, 24, 0, 23⟩, p1 := ⟨387789037440, 24, 2714518646718, 17, 3102308534522, 14, 3877885704299, 13, 55346965468549, 12, 0, 11, 0, 7, 71235430802423, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 445444945902476, 6, 0, 5, 0, 5, 240019844258482, 3, 0, 2⟩, p3 := ⟨0, 24, 164752805637568, 17, 713558241154819, 14, 334182272604400, 13, 79518713569903, 12, 0, 11, 0, 7, 0, 7⟩ }

private def tight_w2_1_n0 : FastRevData :=
  { B := 306448146850305507, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 13037, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 2, u9w := 7, u9a := 60, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 14133, b00 := 76479221853216, b01 := 0, b02 := 86494358048280, b03 := 325036692876168, b04 := 0, c10 := 670141263403160, c11 := 20552795209169, c12 := 745064908341759, c13 := 2898972287219335, c14 := 1289545914, m00 := 0, m01 := 193894285493, m02 := 2852666885875, m03 := 11900539600132, m04 := 3101239, m10 := 193894285493, m11 := -61154595927264, m12 := 0, m13 := 60960701641772, m14 := 67, m20 := 2852666885875, m21 := 0, m22 := -148575149369682, m23 := 72861241241904, m24 := 3628326, m30 := 11900539600132, m31 := 60960701641772, m32 := 72861241241904, m33 := -72861241241903, m34 := 14227069, m40 := 3101239, m41 := 67, m42 := 3628326, m43 := 14227069, m44 := 0, e0 := 0, e1 := 0, e2 := 84505777303180, e3 := 0, e4 := 0, EB := 10528168092747943, EB2 := 3658711274193548, p0 := ⟨0, 77, 16639970280625, 53, 158490101129774, 44, 130483329308331, 41, 49607291046504, 38, 0, 32, 0, 24, 0, 23⟩, p1 := ⟨387789037440, 24, 2714518646718, 17, 3102308534522, 14, 3877885704299, 13, 55346965468549, 12, 0, 11, 0, 7, 71235430802423, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 445444945902476, 6, 0, 5, 0, 5, 240019844258482, 3, 0, 2⟩, p3 := ⟨0, 24, 164752805637568, 17, 713558241154819, 14, 334182272604400, 13, 79518713569903, 12, 0, 11, 0, 7, 0, 7⟩ }

private theorem hdata_w2_1_n0 : mkFastRevDataN2 { moving_w2_1 with tight := false } 0 = data_w2_1_n0 := by decide +kernel

private theorem htight_w2_1_n0 : mkFastRevDataN2 { moving_w2_1 with tight := true } 0 = tight_w2_1_n0 := by decide +kernel

private theorem rev_w2_1_n0_lo :
    checkBoxFuel data_w2_1_n0 268636796408969437 23 0 data_w2_1_n0.u1d 0 data_w2_1_n0.u1t 0 (cutLevel moving_w2_1 - 1) 0 data_w2_1_n0.u1w = true := by
  decide +kernel

private theorem rev_w2_1_n0_hi :
    checkBoxFuel tight_w2_1_n0 268636796408969437 23 0 tight_w2_1_n0.u1d 0 tight_w2_1_n0.u1t (max 0 (cutLevel moving_w2_1)) tight_w2_1_n0.u1u 0 tight_w2_1_n0.u1w = true := by
  decide +kernel

private theorem rev_w2_1_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w2_1) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w2_1.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w2_1 Xstar) n2 Xstar ≤ 268636796408969437 := by
  have hmax : maxN2 moving_w2_1 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w2_1) (n2 := 0) hdata_w2_1_n0 htight_w2_1_n0 rev_w2_1_n0_lo rev_w2_1_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w2_2 := movingWindow (reuseWindow win2) (113, 22, 11, 22) (113, 22, 11, 22)

private theorem guards_w2_2_ok : reverseGuardsBool moving_w2_2 = true := by decide +kernel

private def data_w2_2_n0 : FastRevData :=
  { B := 294786333294932792, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 13037, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 2, u9w := 7, u9a := 60, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 14133, b00 := 76479221853216, b01 := 0, b02 := 86494358048280, b03 := 325036692876168, b04 := 0, c10 := 599445343223634, c11 := 34329943364738, c12 := 608970527377941, c13 := 3064419591618079, c14 := 200109486, m00 := 0, m01 := 323867377967, m02 := 1386690299491, m03 := 11287001166092, m04 := 396093, m10 := 323867377967, m11 := -73944114798779, m12 := 0, m13 := 73620247420813, m14 := 92, m20 := 1386690299491, m21 := 0, m22 := -171201187473298, m23 := 84907248586905, m24 := 316608, m30 := 11287001166092, m31 := 73620247420813, m32 := 84907248586905, m33 := -84907248586904, m34 := 2688680, m40 := 396093, m41 := 92, m42 := 316608, m43 := 2688680, m44 := 0, e0 := 0, e1 := 0, e2 := 30084048269565, e3 := 0, e4 := 0, EB := 9975914434168836, EB2 := 3356885626226842, p0 := ⟨0, 77, 3843453463692, 53, 141746085090733, 44, 123948518248305, 41, 42775426178767, 38, 0, 32, 0, 24, 0, 23⟩, p1 := ⟨647735396438, 24, 4534141437554, 17, 5181878001656, 14, 6477347551704, 13, 67358583053643, 12, 0, 11, 0, 7, 83506712441268, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 395211942265420, 6, 0, 5, 0, 5, 315776162631072, 3, 0, 2⟩, p3 := ⟨0, 24, 208574666363166, 17, 770567347253595, 14, 316631510985564, 13, 108671760385181, 12, 0, 11, 0, 7, 0, 7⟩ }

private def tight_w2_2_n0 : FastRevData :=
  { B := 294786333294932792, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 13037, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 2, u9w := 7, u9a := 60, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 14133, b00 := 76479221853216, b01 := 0, b02 := 86494358048280, b03 := 325036692876168, b04 := 0, c10 := 599445343223634, c11 := 34329943364738, c12 := 608970527377941, c13 := 3064419591618079, c14 := 200109486, m00 := 0, m01 := 323867377967, m02 := 1382812412472, m03 := 10989886411682, m04 := 381366, m10 := 323867377967, m11 := -74105891296233, m12 := 0, m13 := 73782023918267, m14 := 92, m20 := 1382812412472, m21 := 0, m22 := -170926633072368, m23 := 84771910329949, m24 := 315722, m30 := 10989886411682, m31 := 73782023918267, m32 := 84771910329949, m33 := -84771910329948, m34 := 2624826, m40 := 381366, m41 := 92, m42 := 315722, m43 := 2624826, m44 := 0, e0 := 0, e1 := 0, e2 := 30084048269565, e3 := 0, e4 := 0, EB := 9975914434168836, EB2 := 3356885626226842, p0 := ⟨0, 77, 3843453463692, 53, 141746085090733, 44, 123948518248305, 41, 42775426178767, 38, 0, 32, 0, 24, 0, 23⟩, p1 := ⟨647735396438, 24, 4534141437554, 17, 5181878001656, 14, 6477347551704, 13, 67358583053643, 12, 0, 11, 0, 7, 83506712441268, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 395211942265420, 6, 0, 5, 0, 5, 315776162631072, 3, 0, 2⟩, p3 := ⟨0, 24, 208574666363166, 17, 770567347253595, 14, 316631510985564, 13, 108671760385181, 12, 0, 11, 0, 7, 0, 7⟩ }

private theorem hdata_w2_2_n0 : mkFastRevDataN2 { moving_w2_2 with tight := false } 0 = data_w2_2_n0 := by decide +kernel

private theorem htight_w2_2_n0 : mkFastRevDataN2 { moving_w2_2 with tight := true } 0 = tight_w2_2_n0 := by decide +kernel

private theorem rev_w2_2_n0_lo :
    checkBoxFuel data_w2_2_n0 259552942275679840 23 0 data_w2_2_n0.u1d 0 data_w2_2_n0.u1t 0 (cutLevel moving_w2_2 - 1) 0 data_w2_2_n0.u1w = true := by
  decide +kernel

private theorem rev_w2_2_n0_hi :
    checkBoxFuel tight_w2_2_n0 259552942275679840 23 0 tight_w2_2_n0.u1d 0 tight_w2_2_n0.u1t (max 0 (cutLevel moving_w2_2)) tight_w2_2_n0.u1u 0 tight_w2_2_n0.u1w = true := by
  decide +kernel

private theorem rev_w2_2_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w2_2) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w2_2.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w2_2 Xstar) n2 Xstar ≤ 259552942275679840 := by
  have hmax : maxN2 moving_w2_2 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w2_2) (n2 := 0) hdata_w2_2_n0 htight_w2_2_n0 rev_w2_2_n0_lo rev_w2_2_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w2_3 := movingWindow (reuseWindow win2) (113, 14, 7, 14) (113, 14, 7, 14)

private theorem guards_w2_3_ok : reverseGuardsBool moving_w2_3 = true := by decide +kernel

private def data_w2_3_n0 : FastRevData :=
  { B := 262777422219249238, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 13037, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 2, u9w := 7, u9a := 60, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 14133, b00 := 76479221853216, b01 := 0, b02 := 86494358048280, b03 := 325036692876168, b04 := 0, c10 := 500395742815134, c11 := 34329943477802, c12 := 616885960550500, c13 := 2889099628503166, c14 := 154254353, m00 := 0, m01 := 323867377967, m02 := 1380172466309, m03 := 9268553998690, m04 := 233574, m10 := 323867377967, m11 := -77718992239683, m12 := 0, m13 := 77395124861717, m14 := 100, m20 := 1380172466309, m21 := 0, m22 := -174707530187121, m23 := 86663678860407, m24 := 327477, m30 := 9268553998690, m31 := 77395124861717, m32 := 86663678860407, m33 := -86663678860406, m34 := 2262062, m40 := 233574, m41 := 100, m42 := 327477, m43 := 2262062, m44 := 0, e0 := 0, e1 := 0, e2 := 27929421437206, e3 := 0, e4 := 0, EB := 9239150619379582, EB2 := 3032663956001413, p0 := ⟨0, 77, 0, 53, 110332411431635, 44, 107345098876420, 41, 36743859215975, 38, 0, 32, 0, 24, 0, 23⟩, p1 := ⟨647735452134, 24, 4534141276338, 17, 5181877997672, 14, 6477347551040, 13, 71142409466134, 12, 0, 11, 0, 7, 87185332803335, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 401946943563418, 6, 0, 5, 0, 5, 322823952359416, 3, 0, 2⟩, p3 := ⟨0, 24, 188557382763130, 17, 748127166130446, 14, 275346845783000, 13, 124295733007152, 12, 0, 11, 0, 7, 0, 7⟩ }

private def tight_w2_3_n0 : FastRevData :=
  { B := 262777422219249238, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 13037, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 2, u9w := 7, u9a := 60, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 14133, b00 := 76479221853216, b01 := 0, b02 := 86494358048280, b03 := 325036692876168, b04 := 0, c10 := 500395742815134, c11 := 34329943477802, c12 := 616885960550500, c13 := 2889099628503166, c14 := 154254353, m00 := 0, m01 := 323867377967, m02 := 1376324409190, m03 := 8974434166255, m04 := 224297, m10 := 323867377967, m11 := -77877275655830, m12 := 0, m13 := 77553408277864, m14 := 100, m20 := 1376324409190, m21 := 0, m22 := -174432009297426, m23 := 86527842444119, m24 := 326564, m30 := 8974434166255, m31 := 77553408277864, m32 := 86527842444119, m33 := -86527842444118, m34 := 2194755, m40 := 224297, m41 := 100, m42 := 326564, m43 := 2194755, m44 := 0, e0 := 0, e1 := 0, e2 := 27929421437206, e3 := 0, e4 := 0, EB := 9239150619379582, EB2 := 3032663956001413, p0 := ⟨0, 77, 0, 53, 110332411431635, 44, 107345098876420, 41, 36743859215975, 38, 0, 32, 0, 24, 0, 23⟩, p1 := ⟨647735452134, 24, 4534141276338, 17, 5181877997672, 14, 6477347551040, 13, 71142409466134, 12, 0, 11, 0, 7, 87185332803335, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 401946943563418, 6, 0, 5, 0, 5, 322823952359416, 3, 0, 2⟩, p3 := ⟨0, 24, 188557382763130, 17, 748127166130446, 14, 275346845783000, 13, 124295733007152, 12, 0, 11, 0, 7, 0, 7⟩ }

private theorem hdata_w2_3_n0 : mkFastRevDataN2 { moving_w2_3 with tight := false } 0 = data_w2_3_n0 := by decide +kernel

private theorem htight_w2_3_n0 : mkFastRevDataN2 { moving_w2_3 with tight := true } 0 = tight_w2_3_n0 := by decide +kernel

private theorem rev_w2_3_n0_lo :
    checkBoxFuel data_w2_3_n0 234850884964666895 23 0 data_w2_3_n0.u1d 0 data_w2_3_n0.u1t 0 (cutLevel moving_w2_3 - 1) 0 data_w2_3_n0.u1w = true := by
  decide +kernel

private theorem rev_w2_3_n0_hi :
    checkBoxFuel tight_w2_3_n0 234850884964666895 23 0 tight_w2_3_n0.u1d 0 tight_w2_3_n0.u1t (max 0 (cutLevel moving_w2_3)) tight_w2_3_n0.u1u 0 tight_w2_3_n0.u1w = true := by
  decide +kernel

private theorem rev_w2_3_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w2_3) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w2_3.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w2_3 Xstar) n2 Xstar ≤ 234850884964666895 := by
  have hmax : maxN2 moving_w2_3 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w2_3) (n2 := 0) hdata_w2_3_n0 htight_w2_3_n0 rev_w2_3_n0_lo rev_w2_3_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w2_4 := movingWindow (reuseWindow win2) (56, 30, 15, 30) (56, 30, 15, 30)

private theorem guards_w2_4_ok : reverseGuardsBool moving_w2_4 = true := by decide +kernel

private def data_w2_4_n0 : FastRevData :=
  { B := 276989618334907156, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 13037, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 2, u9w := 7, u9a := 60, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 14133, b00 := 76479221853216, b01 := 0, b02 := 86494358048280, b03 := 325036692876168, b04 := 0, c10 := 693533256079674, c11 := 34329942446093, c12 := 454505302879724, c13 := 2595136562295372, c14 := 179134113, m00 := 0, m01 := 323867377967, m02 := 1375891875638, m03 := 13211959934946, m04 := 572878, m10 := 323867377967, m11 := -41413887204594, m12 := 0, m13 := 41090019826628, m14 := 27, m20 := 1375891875638, m21 := 0, m22 := -109979851398784, m23 := 54301979761574, m24 := 126273, m30 := 13211959934946, m31 := 41090019826628, m32 := 54301979761574, m33 := -54301979761573, m34 := 1786913, m40 := 572878, m41 := 27, m42 := 126273, m43 := 1786913, m44 := 0, e0 := 0, e1 := 0, e2 := 57136667335208, e3 := 0, e4 := 0, EB := 9803551536519890, EB2 := 3324932813363129, p0 := ⟨0, 77, 19129215534506, 53, 160913832943338, 44, 139387769283662, 41, 48432351757289, 38, 0, 32, 0, 24, 0, 23⟩, p1 := ⟨647734943908, 24, 4534142747434, 17, 5181878034026, 14, 6477347557099, 13, 34968805057259, 12, 0, 11, 0, 7, 51336369252638, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 273215902567014, 6, 0, 5, 0, 5, 195965936615863, 3, 0, 2⟩, p3 := ⟨0, 24, 94140088184909, 17, 616708931182372, 14, 352337245550573, 13, 36284533287902, 12, 0, 11, 0, 7, 0, 7⟩ }

private def tight_w2_4_n0 : FastRevData :=
  { B := 276989618334907156, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 13037, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 2, u9w := 7, u9a := 60, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 14133, b00 := 76479221853216, b01 := 0, b02 := 86494358048280, b03 := 325036692876168, b04 := 0, c10 := 693533256079674, c11 := 34329942446093, c12 := 454505302879724, c13 := 2595136562295372, c14 := 179134113, m00 := 0, m01 := 323867377967, m02 := 1372073648420, m03 := 12915781839401, m04 := 552861, m10 := 323867377967, m11 := -41600100356247, m12 := 0, m13 := 41276232978281, m14 := 27, m20 := 1372073648420, m21 := 0, m22 := -109756103283780, m23 := 54192014817681, m24 := 125923, m30 := 12915781839401, m31 := 41276232978281, m32 := 54192014817681, m33 := -54192014817680, m34 := 1765984, m40 := 552861, m41 := 27, m42 := 125923, m43 := 1765984, m44 := 0, e0 := 0, e1 := 0, e2 := 57136667335208, e3 := 0, e4 := 0, EB := 9803551536519890, EB2 := 3324932813363129, p0 := ⟨0, 77, 19129215534506, 53, 160913832943338, 44, 139387769283662, 41, 48432351757289, 38, 0, 32, 0, 24, 0, 23⟩, p1 := ⟨647734943908, 24, 4534142747434, 17, 5181878034026, 14, 6477347557099, 13, 34968805057259, 12, 0, 11, 0, 7, 51336369252638, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 273215902567014, 6, 0, 5, 0, 5, 195965936615863, 3, 0, 2⟩, p3 := ⟨0, 24, 94140088184909, 17, 616708931182372, 14, 352337245550573, 13, 36284533287902, 12, 0, 11, 0, 7, 0, 7⟩ }

private theorem hdata_w2_4_n0 : mkFastRevDataN2 { moving_w2_4 with tight := false } 0 = data_w2_4_n0 := by decide +kernel

private theorem htight_w2_4_n0 : mkFastRevDataN2 { moving_w2_4 with tight := true } 0 = tight_w2_4_n0 := by decide +kernel

private theorem rev_w2_4_n0_lo :
    checkBoxFuel data_w2_4_n0 245138662200513420 23 0 data_w2_4_n0.u1d 0 data_w2_4_n0.u1t 0 (cutLevel moving_w2_4 - 1) 0 data_w2_4_n0.u1w = true := by
  decide +kernel

private theorem rev_w2_4_n0_hi :
    checkBoxFuel tight_w2_4_n0 245138662200513420 23 0 tight_w2_4_n0.u1d 0 tight_w2_4_n0.u1t (max 0 (cutLevel moving_w2_4)) tight_w2_4_n0.u1u 0 tight_w2_4_n0.u1w = true := by
  decide +kernel

private theorem rev_w2_4_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w2_4) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w2_4.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w2_4 Xstar) n2 Xstar ≤ 245138662200513420 := by
  have hmax : maxN2 moving_w2_4 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w2_4) (n2 := 0) hdata_w2_4_n0 htight_w2_4_n0 rev_w2_4_n0_lo rev_w2_4_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w2_5 := movingWindow (reuseWindow win2) (56, 14, 7, 14) (56, 14, 7, 14)

private theorem guards_w2_5_ok : reverseGuardsBool moving_w2_5 = true := by decide +kernel

private def data_w2_5_n0 : FastRevData :=
  { B := 219397828322473101, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 13037, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 2, u9w := 7, u9a := 60, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 14133, b00 := 76479221853216, b01 := 0, b02 := 86494358048280, b03 := 325036692876168, b04 := 0, c10 := 495915749093335, c11 := 34329942672221, c12 := 470727379655539, c13 := 2247123467963889, c14 := 100792850, m00 := 0, m01 := 323867377967, m02 := 1363079933526, m03 := 9184800588055, m04 := 230682, m10 := 323867377967, m11 := -49026193895510, m12 := 0, m13 := 48702326517544, m14 := 43, m20 := 1363079933526, m21 := 0, m22 := -117137334144721, m23 := 57887127105598, m24 := 149507, m30 := 9184800588055, m31 := 48702326517544, m32 := 57887127105598, m33 := -57887127105597, m34 := 1260123, m40 := 230682, m41 := 43, m42 := 149507, m43 := 1260123, m44 := 0, e0 := 0, e1 := 0, e2 := 50864329894199, e3 := 0, e4 := 0, EB := 8338595689657481, EB2 := 2679316359528526, p0 := ⟨0, 77, 0, 53, 109675569993265, 44, 106270721447683, 41, 36398464249250, 38, 0, 32, 0, 24, 0, 23⟩, p1 := ⟨647735055300, 24, 4534142425002, 17, 5181878026058, 14, 6477347555771, 13, 42597210948371, 12, 0, 11, 0, 7, 59025388642851, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 286974450079139, 6, 0, 5, 0, 5, 212235019568636, 3, 0, 2⟩, p3 := ⟨0, 24, 56310443848545, 17, 570567004266315, 14, 270023806656531, 13, 67611539073502, 12, 0, 11, 0, 7, 0, 7⟩ }

private def tight_w2_5_n0 : FastRevData :=
  { B := 219397828322473101, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 13037, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 23, u9t := 7, u9u := 2, u9w := 7, u9a := 60, q1d := 155, q1t := 49, q1u := 22, q1w := 49, A1 := 14133, b00 := 76479221853216, b01 := 0, b02 := 86494358048280, b03 := 325036692876168, b04 := 0, c10 := 495915749093335, c11 := 34329942672221, c12 := 470727379655539, c13 := 2247123467963889, c14 := 100792850, m00 := 0, m01 := 323867377967, m02 := 1359321366108, m03 := 8894519863768, m04 := 221526, m10 := 323867377967, m11 := -49205221024218, m12 := 0, m13 := 48881353646252, m14 := 43, m20 := 1359321366108, m21 := 0, m22 := -116911068386144, m23 := 57775873510019, m24 := 149094, m30 := 8894519863768, m31 := 48881353646252, m32 := 57775873510019, m33 := -57775873510018, m34 := 1231089, m40 := 221526, m41 := 43, m42 := 149094, m43 := 1231089, m44 := 0, e0 := 0, e1 := 0, e2 := 50864329894199, e3 := 0, e4 := 0, EB := 8338595689657481, EB2 := 2679316359528526, p0 := ⟨0, 77, 0, 53, 109675569993265, 44, 106270721447683, 41, 36398464249250, 38, 0, 32, 0, 24, 0, 23⟩, p1 := ⟨647735055300, 24, 4534142425002, 17, 5181878026058, 14, 6477347555771, 13, 42597210948371, 12, 0, 11, 0, 7, 59025388642851, 7⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 286974450079139, 6, 0, 5, 0, 5, 212235019568636, 3, 0, 2⟩, p3 := ⟨0, 24, 56310443848545, 17, 570567004266315, 14, 270023806656531, 13, 67611539073502, 12, 0, 11, 0, 7, 0, 7⟩ }

private theorem hdata_w2_5_n0 : mkFastRevDataN2 { moving_w2_5 with tight := false } 0 = data_w2_5_n0 := by decide +kernel

private theorem htight_w2_5_n0 : mkFastRevDataN2 { moving_w2_5 with tight := true } 0 = tight_w2_5_n0 := by decide +kernel

private theorem rev_w2_5_n0_lo :
    checkBoxFuel data_w2_5_n0 204786258285650873 23 0 data_w2_5_n0.u1d 0 data_w2_5_n0.u1t 0 (cutLevel moving_w2_5 - 1) 0 data_w2_5_n0.u1w = true := by
  decide +kernel

private theorem rev_w2_5_n0_hi :
    checkBoxFuel tight_w2_5_n0 204786258285650873 23 0 tight_w2_5_n0.u1d 0 tight_w2_5_n0.u1t (max 0 (cutLevel moving_w2_5)) tight_w2_5_n0.u1u 0 tight_w2_5_n0.u1w = true := by
  decide +kernel

private theorem rev_w2_5_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w2_5) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w2_5.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w2_5 Xstar) n2 Xstar ≤ 204786258285650873 := by
  have hmax : maxN2 moving_w2_5 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w2_5) (n2 := 0) hdata_w2_5_n0 htight_w2_5_n0 rev_w2_5_n0_lo rev_w2_5_n0_hi hch hlb hle
  | _ + 1 => omega

theorem price_w2 : AdaptiveCover win2 274454637009550341 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (95, 29, 13, 29) at h₀
  change leCap4 (addCap4 s₁ m₁) (186, 60, 29, 60) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h_0 : s₁.1 ≤ 69
  · left
    refine ⟨(95, 29, 13, 29), (186, 60, 29, 60), (95, 29, 13, 29), (69, 60, 29, 60),
      318558826946791217, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w2_0_ok, fun hn2 hch hlb hle => rev_w2_0_ok hn2 hch hlb hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (95, 29, 13, 29)
      simp only [leCap4]; omega
    · change leCap4 m₁ (186, 60, 29, 60)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · by_cases h_2 : s₁.2.2.2 ≤ 28
    · left
      refine ⟨(95, 29, 13, 29), (186, 60, 29, 60), (95, 29, 13, 29), (186, 28, 14, 28),
        318558826946791217, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w2_0_ok, fun hn2 hch hlb hle => rev_w2_0_ok hn2 hch hlb hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (95, 29, 13, 29)
        simp only [leCap4]; omega
      · change leCap4 m₁ (186, 60, 29, 60)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · by_cases h_4 : s₁.1 ≤ 72
      · left
        refine ⟨(95, 29, 13, 29), (116, 31, 15, 31), (95, 29, 13, 29), (72, 60, 29, 60),
          268636796408969437, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
          by decide +kernel, guards_w2_1_ok, fun hn2 hch hlb hle => rev_w2_1_ok hn2 hch hlb hle⟩
        · simp only [leCap4]; omega
        · simp only [leCap4]; omega
        · change leCap4 m₀ (95, 29, 13, 29)
          simp only [leCap4]; omega
        · change leCap4 m₁ (116, 31, 15, 31)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      · by_cases h_6 : s₁.2.2.2 ≤ 29
        · left
          refine ⟨(95, 29, 13, 29), (116, 31, 15, 31), (95, 29, 13, 29), (186, 29, 14, 29),
            268636796408969437, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
            by decide +kernel, guards_w2_1_ok, fun hn2 hch hlb hle => rev_w2_1_ok hn2 hch hlb hle⟩
          · simp only [leCap4]; omega
          · simp only [leCap4]; omega
          · change leCap4 m₀ (95, 29, 13, 29)
            simp only [leCap4]; omega
          · change leCap4 m₁ (116, 31, 15, 31)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        · by_cases h_8 : s₁.1 ≤ 129
          · by_cases h_9 : s₁.2.2.2 ≤ 45
            · by_cases h_10 : s₁.1 ≤ 101
              · by_cases h_11 : s₁.2.2.2 ≤ 37
                · left
                  refine ⟨(95, 29, 13, 29), (116, 31, 15, 31), (95, 29, 13, 29), (101, 37, 18, 37),
                    268636796408969437, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w2_1_ok, fun hn2 hch hlb hle => rev_w2_1_ok hn2 hch hlb hle⟩
                  · simp only [leCap4]; omega
                  · simp only [leCap4]; omega
                  · change leCap4 m₀ (95, 29, 13, 29)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (116, 31, 15, 31)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                · right
                  refine ⟨(113, 22, 11, 22), (113, 22, 11, 22), (0, 0, 0, 0), (101, 45, 22, 45),
                    259552942275679840, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w2_2_ok, fun hn2 hch hlb hle => rev_w2_2_ok hn2 hch hlb hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (113, 22, 11, 22)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (113, 22, 11, 22)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
              · by_cases h_14 : s₁.2.2.2 ≤ 37
                · left
                  refine ⟨(95, 29, 13, 29), (116, 31, 15, 31), (95, 29, 13, 29), (129, 37, 18, 37),
                    268636796408969437, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w2_1_ok, fun hn2 hch hlb hle => rev_w2_1_ok hn2 hch hlb hle⟩
                  · simp only [leCap4]; omega
                  · simp only [leCap4]; omega
                  · change leCap4 m₀ (95, 29, 13, 29)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (116, 31, 15, 31)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                · right
                  refine ⟨(113, 22, 11, 22), (113, 22, 11, 22), (0, 0, 0, 0), (129, 45, 22, 45),
                    259552942275679840, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w2_2_ok, fun hn2 hch hlb hle => rev_w2_2_ok hn2 hch hlb hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (113, 22, 11, 22)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (113, 22, 11, 22)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
            · right
              refine ⟨(113, 14, 7, 14), (113, 14, 7, 14), (0, 0, 0, 0), (129, 60, 29, 60),
                234850884964666895, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w2_3_ok, fun hn2 hch hlb hle => rev_w2_3_ok hn2 hch hlb hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (113, 14, 7, 14)
                simp only [leCap4]; omega
              · change leCap4 m₁ (113, 14, 7, 14)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
          · by_cases h_18 : s₁.2.2.2 ≤ 45
            · right
              refine ⟨(56, 30, 15, 30), (56, 30, 15, 30), (0, 0, 0, 0), (186, 45, 22, 45),
                245138662200513420, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w2_4_ok, fun hn2 hch hlb hle => rev_w2_4_ok hn2 hch hlb hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (56, 30, 15, 30)
                simp only [leCap4]; omega
              · change leCap4 m₁ (56, 30, 15, 30)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            · right
              refine ⟨(56, 14, 7, 14), (56, 14, 7, 14), (0, 0, 0, 0), (186, 60, 29, 60),
                204786258285650873, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w2_5_ok, fun hn2 hch hlb hle => rev_w2_5_ok hn2 hch hlb hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (56, 14, 7, 14)
                simp only [leCap4]; omega
              · change leCap4 m₁ (56, 14, 7, 14)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
