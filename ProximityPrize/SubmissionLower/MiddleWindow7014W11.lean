import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win11)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w11_0 := movingWindow win11 (56, 16, 8, 17) (139, 45, 21, 45)

private def data_w11_0 : FastRevData :=
  { B := 344949182118594192, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 59873, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 31, u9t := 9, u9u := 4, u9w := 9, u9a := 314, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 98879, b00 := 75315617294400, b01 := 0, b02 := 69433826229504, b03 := 326869779057696, b04 := 0, c10 := 685248187258229, c11 := 33852277371997, c12 := 648575947552708, c13 := 3008499333348734, c14 := 724532260, m00 := 0, m01 := 304691020062, m02 := 2077452668012, m03 := 12191269824675, m04 := 1747316, m10 := 304691020062, m11 := -60048418547167, m12 := 0, m13 := 59743727527106, m14 := 319322, m20 := 2077452668012, m21 := 0, m22 := -145947447371571, m23 := 71934997351780, m24 := 1365710, m30 := 12191269824675, m31 := 59743727527106, m32 := 71934997351780, m33 := -71934997351779, m34 := 7720990, m40 := 1747316, m41 := 319322, m42 := 1365710, m43 := 7720990, m44 := 0, e0 := 88342291176955, e1 := 2214019497813, e2 := 0, e3 := 603604001697537, e4 := 127702017, EB := 9954530588537347, p0 := ⟨0, 81, 35280013815003, 59, 132619302433101, 48, 5878237310573, 43, 165116291619329, 36, 370965699405501, 35, 0, 35, 0, 31⟩, p1 := ⟨3642106504041, 25, 2423273882148, 18, 4568122180676, 15, 932706549870, 14, 6379903304469, 11, 5484341677377, 11, 3659614924163, 11, 0, 9⟩, p2 := ⟨0, 11, 0, 8, 0, 7, 183422751598426, 6, 0, 5, 262646237604312, 5, 147448799067374, 5, 143784807436502, 4⟩, p3 := ⟨0, 25, 188819964850987, 18, 671325320014636, 15, 0, 14, 653375327777282, 11, 1230050327254910, 11, 0, 11, 0, 9⟩ }

private def tight_w11_0 : FastRevData :=
  { B := 344949182118594192, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 59873, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 31, u9t := 9, u9u := 4, u9w := 9, u9a := 314, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 98879, b00 := 75315617294400, b01 := 0, b02 := 69433826229504, b03 := 326869779057696, b04 := 0, c10 := 685248187258229, c11 := 33852277371997, c12 := 648575947552708, c13 := 3008499333348734, c14 := 724532260, m00 := 0, m01 := 304691020062, m02 := 2062763568702, m03 := 10942376777178, m04 := 1544514, m10 := 304691020062, m11 := -60809307073150, m12 := 0, m13 := 60504616053089, m14 := 324321, m20 := 2062763568702, m21 := 0, m22 := -144956749229232, m23 := 71446992830266, m24 := 1354332, m30 := 10942376777178, m31 := 60504616053089, m32 := 71446992830266, m33 := -71446992830265, m34 := 7229064, m40 := 1544514, m41 := 324321, m42 := 1354332, m43 := 7229064, m44 := 0, e0 := 88342291176955, e1 := 2214019497813, e2 := 0, e3 := 603604001697537, e4 := 127702017, EB := 9954530588537347, p0 := ⟨0, 81, 35280013815003, 59, 132619302433101, 48, 5878237310573, 43, 165116291619329, 36, 370965699405501, 35, 0, 35, 0, 31⟩, p1 := ⟨3642106504041, 25, 2423273882148, 18, 4568122180676, 15, 932706549870, 14, 6379903304469, 11, 5484341677377, 11, 3659614924163, 11, 0, 9⟩, p2 := ⟨0, 11, 0, 8, 0, 7, 183422751598426, 6, 0, 5, 262646237604312, 5, 147448799067374, 5, 143784807436502, 4⟩, p3 := ⟨0, 25, 188819964850987, 18, 671325320014636, 15, 0, 14, 653375327777282, 11, 1230050327254910, 11, 0, 11, 0, 9⟩ }

private theorem hdata_w11_0 : mkFastRevData { moving_w11_0 with tight := false } = data_w11_0 := by decide +kernel

private theorem htight_w11_0 : mkFastRevData { moving_w11_0 with tight := true } = tight_w11_0 := by decide +kernel

private theorem guards_w11_0_ok : reverseGuardsBool moving_w11_0 = true := by decide +kernel

private theorem rev_w11_0_lo :
    checkBoxFuel data_w11_0 288217761008100907 23 0 data_w11_0.u1d 0 data_w11_0.u1t 0 (cutLevel moving_w11_0 - 1) 0 data_w11_0.u1w = true := by
  decide +kernel

private theorem rev_w11_0_hi :
    checkBoxFuel tight_w11_0 288217761008100907 23 0 tight_w11_0.u1d 0 tight_w11_0.u1t (cutLevel moving_w11_0) tight_w11_0.u1u 0 tight_w11_0.u1w = true := by
  decide +kernel

private theorem rev_w11_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w11_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w11_0 Xstar) Xstar ≤ 288217761008100907 :=
  reverse_check_cut (W := moving_w11_0) hdata_w11_0 htight_w11_0 rev_w11_0_lo rev_w11_0_hi hch hle

private def moving_w11_1 := movingWindow win11 (39, 16, 8, 17) (139, 45, 21, 45)

private def data_w11_1 : FastRevData :=
  { B := 334629444391377624, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 59873, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 31, u9t := 9, u9u := 4, u9w := 9, u9a := 314, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 98879, b00 := 75315617294400, b01 := 0, b02 := 69433826229504, b03 := 326869779057696, b04 := 0, c10 := 683123545506084, c11 := 33849998410782, c12 := 617029009948612, c13 := 2863425185901130, c14 := 646934462, m00 := 0, m01 := 304691020062, m02 := 2070645056713, m03 := 12152693360648, m04 := 1740570, m10 := 304691020062, m11 := -53971492463621, m12 := 0, m13 := 53666801443560, m14 := 296274, m20 := 2070645056713, m21 := 0, m22 := -133709634665124, m23 := 65819494804207, m24 := 1131414, m30 := 12152693360648, m31 := 53666801443560, m32 := 65819494804207, m33 := -65819494804206, m34 := 6349603, m40 := 1740570, m41 := 296274, m42 := 1131414, m43 := 6349603, m44 := 0, e0 := 88012529357950, e1 := 2167342897258, e2 := 0, e3 := 585784361793315, e4 := 117746580, EB := 9756926723119048, p0 := ⟨0, 81, 35289897232768, 59, 132189145796238, 48, 5862404050307, 43, 164560540836597, 36, 369654739392225, 35, 0, 35, 0, 31⟩, p1 := ⟨3642967690664, 25, 2424428072835, 18, 4568313116582, 15, 931180272549, 14, 6381432362382, 11, 5484353034662, 11, 3659390519353, 11, 0, 9⟩, p2 := ⟨0, 11, 0, 8, 0, 7, 171520162958971, 6, 0, 5, 255204437558643, 5, 141159070718401, 5, 120948919350692, 4⟩, p3 := ⟨0, 25, 155595922237253, 18, 639423296279843, 15, 0, 14, 632626215390062, 11, 1182133926810196, 11, 0, 11, 0, 9⟩ }

private def tight_w11_1 : FastRevData :=
  { B := 334629444391377624, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 59873, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 31, u9t := 9, u9u := 4, u9w := 9, u9a := 314, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 98879, b00 := 75315617294400, b01 := 0, b02 := 69433826229504, b03 := 326869779057696, b04 := 0, c10 := 683123545506084, c11 := 33849998410782, c12 := 617029009948612, c13 := 2863425185901130, c14 := 646934462, m00 := 0, m01 := 304691020062, m02 := 2056051839252, m03 := 10908818129930, m04 := 1538586, m10 := 304691020062, m11 := -54758113547242, m12 := 0, m13 := 54453422527181, m14 := 301442, m20 := 2056051839252, m21 := 0, m22 := -132780533153471, m23 := 65362240657110, m24 := 1122014, m30 := 10908818129930, m31 := 54453422527181, m32 := 65362240657110, m33 := -65362240657109, m34 := 6000588, m40 := 1538586, m41 := 301442, m42 := 1122014, m43 := 6000588, m44 := 0, e0 := 88012529357950, e1 := 2167342897258, e2 := 0, e3 := 585784361793315, e4 := 117746580, EB := 9756926723119048, p0 := ⟨0, 81, 35289897232768, 59, 132189145796238, 48, 5862404050307, 43, 164560540836597, 36, 369654739392225, 35, 0, 35, 0, 31⟩, p1 := ⟨3642967690664, 25, 2424428072835, 18, 4568313116582, 15, 931180272549, 14, 6381432362382, 11, 5484353034662, 11, 3659390519353, 11, 0, 9⟩, p2 := ⟨0, 11, 0, 8, 0, 7, 171520162958971, 6, 0, 5, 255204437558643, 5, 141159070718401, 5, 120948919350692, 4⟩, p3 := ⟨0, 25, 155595922237253, 18, 639423296279843, 15, 0, 14, 632626215390062, 11, 1182133926810196, 11, 0, 11, 0, 9⟩ }

private theorem hdata_w11_1 : mkFastRevData { moving_w11_1 with tight := false } = data_w11_1 := by decide +kernel

private theorem htight_w11_1 : mkFastRevData { moving_w11_1 with tight := true } = tight_w11_1 := by decide +kernel

private theorem guards_w11_1_ok : reverseGuardsBool moving_w11_1 = true := by decide +kernel

private theorem rev_w11_1_lo :
    checkBoxFuel data_w11_1 286463765235342098 23 0 data_w11_1.u1d 0 data_w11_1.u1t 0 (cutLevel moving_w11_1 - 1) 0 data_w11_1.u1w = true := by
  decide +kernel

private theorem rev_w11_1_hi :
    checkBoxFuel tight_w11_1 286463765235342098 23 0 tight_w11_1.u1d 0 tight_w11_1.u1t (cutLevel moving_w11_1) tight_w11_1.u1u 0 tight_w11_1.u1w = true := by
  decide +kernel

private theorem rev_w11_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w11_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w11_1 Xstar) Xstar ≤ 286463765235342098 :=
  reverse_check_cut (W := moving_w11_1) hdata_w11_1 htight_w11_1 rev_w11_1_lo rev_w11_1_hi hch hle

private def moving_w11_2 := movingWindow (reuseWindow win11) (58, 13, 6, 13) (58, 13, 6, 13)

private def data_w11_2 : FastRevData :=
  { B := 317175322309228212, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 59873, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 31, u9t := 9, u9u := 4, u9w := 9, u9a := 314, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 98879, b00 := 75315617294400, b01 := 0, b02 := 69433826229504, b03 := 326869779057696, b04 := 0, c10 := 656763641688674, c11 := 33820707775205, c12 := 695876497433078, c13 := 3022863528618482, c14 := 145550551, m00 := 0, m01 := 304691020061, m02 := 2282543329985, m03 := 11543060959656, m04 := 301320, m10 := 304691020061, m11 := -64475197817126, m12 := 0, m13 := 64170506797066, m14 := 46, m20 := 2282543329985, m21 := 0, m22 := -153709678843426, m23 := 75713567756722, m24 := 355342, m30 := 11543060959656, m31 := 64170506797066, m32 := 75713567756722, m33 := -75713567756721, m34 := 1736504, m40 := 301320, m41 := 46, m42 := 355342, m43 := 1736504, m44 := 0, e0 := 82703372230134, e1 := 1523546554423, e2 := 0, e3 := 586192524580411, e4 := 24986495, EB := 9763250877532943, p0 := ⟨0, 81, 30071598269821, 59, 128372980493895, 48, 4754490860538, 43, 160167942130399, 36, 361365677968045, 35, 0, 35, 0, 31⟩, p1 := ⟨3656290598486, 25, 2437525796778, 18, 4570364906879, 15, 914076180225, 14, 6398508293833, 11, 5484438335706, 11, 3656292685414, 11, 0, 9⟩, p2 := ⟨0, 11, 0, 8, 0, 7, 200472985709698, 6, 0, 5, 278165720951053, 5, 152554796872849, 5, 146698365680265, 4⟩, p3 := ⟨0, 25, 200475301922789, 18, 680227662113247, 15, 0, 14, 648683258029597, 11, 1243344464644379, 11, 0, 11, 0, 9⟩ }

private def tight_w11_2 : FastRevData :=
  { B := 317175322309228212, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 59873, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 31, u9t := 9, u9u := 4, u9w := 9, u9a := 314, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 98879, b00 := 75315617294400, b01 := 0, b02 := 69433826229504, b03 := 326869779057696, b04 := 0, c10 := 656763641688674, c11 := 33820707775205, c12 := 695876497433078, c13 := 3022863528618482, c14 := 145550551, m00 := 0, m01 := 304691020061, m02 := 2266243420658, m03 := 10299045487743, m04 := 265372, m10 := 304691020061, m11 := -65226956027381, m12 := 0, m13 := 64922265007321, m14 := 46, m20 := 2266243420658, m21 := 0, m22 := -152708864410784, m23 := 75221310495064, m24 := 352381, m30 := 10299045487743, m31 := 64922265007321, m32 := 75221310495064, m33 := -75221310495063, m34 := 1606291, m40 := 265372, m41 := 46, m42 := 352381, m43 := 1606291, m44 := 0, e0 := 82703372230134, e1 := 1523546554423, e2 := 0, e3 := 586192524580411, e4 := 24986495, EB := 9763250877532943, p0 := ⟨0, 81, 30071598269821, 59, 128372980493895, 48, 4754490860538, 43, 160167942130399, 36, 361365677968045, 35, 0, 35, 0, 31⟩, p1 := ⟨3656290598486, 25, 2437525796778, 18, 4570364906879, 15, 914076180225, 14, 6398508293833, 11, 5484438335706, 11, 3656292685414, 11, 0, 9⟩, p2 := ⟨0, 11, 0, 8, 0, 7, 200472985709698, 6, 0, 5, 278165720951053, 5, 152554796872849, 5, 146698365680265, 4⟩, p3 := ⟨0, 25, 200475301922789, 18, 680227662113247, 15, 0, 14, 648683258029597, 11, 1243344464644379, 11, 0, 11, 0, 9⟩ }

private theorem hdata_w11_2 : mkFastRevData { moving_w11_2 with tight := false } = data_w11_2 := by decide +kernel

private theorem htight_w11_2 : mkFastRevData { moving_w11_2 with tight := true } = tight_w11_2 := by decide +kernel

private theorem guards_w11_2_ok : reverseGuardsBool moving_w11_2 = true := by decide +kernel

private theorem rev_w11_2_lo :
    checkBoxFuel data_w11_2 260826113631333639 23 0 data_w11_2.u1d 0 data_w11_2.u1t 0 (cutLevel moving_w11_2 - 1) 0 data_w11_2.u1w = true := by
  decide +kernel

private theorem rev_w11_2_hi :
    checkBoxFuel tight_w11_2 260826113631333639 23 0 tight_w11_2.u1d 0 tight_w11_2.u1t (cutLevel moving_w11_2) tight_w11_2.u1u 0 tight_w11_2.u1w = true := by
  decide +kernel

private theorem rev_w11_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w11_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w11_2 Xstar) Xstar ≤ 260826113631333639 :=
  reverse_check_cut (W := moving_w11_2) hdata_w11_2 htight_w11_2 rev_w11_2_lo rev_w11_2_hi hch hle

private def moving_w11_3 := movingWindow (reuseWindow win11) (44, 10, 5, 10) (44, 10, 5, 10)

private def data_w11_3 : FastRevData :=
  { B := 293598441334440890, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 59873, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 31, u9t := 9, u9u := 4, u9w := 9, u9a := 314, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 98879, b00 := 75315617294400, b01 := 0, b02 := 69433826229504, b03 := 326869779057696, b04 := 0, c10 := 615596925346556, c11 := 33820706687536, c12 := 589446186465131, c13 := 2809388408369732, c14 := 107674936, m00 := 0, m01 := 304691020061, m02 := 1752223218802, m03 := 10975180743689, m04 := 225846, m10 := 304691020061, m11 := -58503956209906, m12 := 0, m13 := 58199265189846, m14 := 35, m20 := 1752223218802, m21 := 0, m22 := -140101115085869, m23 := 69174445933534, m24 := 150987, m30 := 10975180743689, m31 := 58199265189846, m32 := 69174445933534, m33 := -69174445933533, m34 := 1325756, m40 := 225846, m41 := 35, m42 := 150987, m43 := 1325756, m44 := 0, e0 := 78862264584965, e1 := 1523524684960, e2 := 0, e3 := 560401957703839, e4 := 18709456, EB := 9304853400561089, p0 := ⟨0, 81, 21638417056318, 59, 121011786835735, 48, 5255993553461, 43, 152042640514196, 36, 347312588841458, 35, 0, 35, 0, 31⟩, p1 := ⟨3656290991197, 25, 2437526362013, 18, 4570365001105, 15, 914075434128, 14, 6398509041701, 11, 5484438341778, 11, 3656292579077, 11, 0, 9⟩, p2 := ⟨0, 11, 0, 8, 0, 7, 162643540323798, 6, 0, 5, 242122265484934, 5, 141774657122243, 5, 151210523791141, 4⟩, p3 := ⟨0, 25, 154529748237692, 18, 638105873184011, 15, 0, 14, 613865686448598, 11, 1182388717099383, 11, 0, 11, 0, 9⟩ }

private def tight_w11_3 : FastRevData :=
  { B := 293598441334440890, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 59873, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 31, u9t := 9, u9u := 4, u9w := 9, u9a := 314, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 98879, b00 := 75315617294400, b01 := 0, b02 := 69433826229504, b03 := 326869779057696, b04 := 0, c10 := 615596925346556, c11 := 33820706687536, c12 := 589446186465131, c13 := 2809388408369732, c14 := 107674936, m00 := 0, m01 := 304691020061, m02 := 1737687534956, m03 := 9739200168255, m04 := 198377, m10 := 304691020061, m11 := -59271564750290, m12 := 0, m13 := 58966873730230, m14 := 35, m20 := 1737687534956, m21 := 0, m22 := -139149835331923, m23 := 68706073898484, m24 := 149734, m30 := 9739200168255, m31 := 58966873730230, m32 := 68706073898484, m33 := -68706073898483, m34 := 1227733, m40 := 198377, m41 := 35, m42 := 149734, m43 := 1227733, m44 := 0, e0 := 78862264584965, e1 := 1523524684960, e2 := 0, e3 := 560401957703839, e4 := 18709456, EB := 9304853400561089, p0 := ⟨0, 81, 21638417056318, 59, 121011786835735, 48, 5255993553461, 43, 152042640514196, 36, 347312588841458, 35, 0, 35, 0, 31⟩, p1 := ⟨3656290991197, 25, 2437526362013, 18, 4570365001105, 15, 914075434128, 14, 6398509041701, 11, 5484438341778, 11, 3656292579077, 11, 0, 9⟩, p2 := ⟨0, 11, 0, 8, 0, 7, 162643540323798, 6, 0, 5, 242122265484934, 5, 141774657122243, 5, 151210523791141, 4⟩, p3 := ⟨0, 25, 154529748237692, 18, 638105873184011, 15, 0, 14, 613865686448598, 11, 1182388717099383, 11, 0, 11, 0, 9⟩ }

private theorem hdata_w11_3 : mkFastRevData { moving_w11_3 with tight := false } = data_w11_3 := by decide +kernel

private theorem htight_w11_3 : mkFastRevData { moving_w11_3 with tight := true } = tight_w11_3 := by decide +kernel

private theorem guards_w11_3_ok : reverseGuardsBool moving_w11_3 = true := by decide +kernel

private theorem rev_w11_3_lo :
    checkBoxFuel data_w11_3 250042630900030476 23 0 data_w11_3.u1d 0 data_w11_3.u1t 0 (cutLevel moving_w11_3 - 1) 0 data_w11_3.u1w = true := by
  decide +kernel

private theorem rev_w11_3_hi :
    checkBoxFuel tight_w11_3 250042630900030476 23 0 tight_w11_3.u1d 0 tight_w11_3.u1t (cutLevel moving_w11_3) tight_w11_3.u1u 0 tight_w11_3.u1w = true := by
  decide +kernel

private theorem rev_w11_3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w11_3.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w11_3 Xstar) Xstar ≤ 250042630900030476 :=
  reverse_check_cut (W := moving_w11_3) hdata_w11_3 htight_w11_3 rev_w11_3_lo rev_w11_3_hi hch hle

theorem price_w11 : AdaptiveCover win11 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (56, 16, 8, 17) at h₀
  change leCap4 (addCap4 s₁ m₁) (139, 45, 21, 45) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 80
  · by_cases hc : s₀.1 ≤ 16
    · left
      refine ⟨(56, 16, 8, 17), (139, 45, 21, 45), (16, 16, 8, 17), (80, 45, 21, 45),
        288217761008100907, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w11_0_ok, fun hch hle => rev_w11_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (56, 16, 8, 17)
        simp only [leCap4]; omega
      · change leCap4 m₁ (139, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(39, 16, 8, 17), (139, 45, 21, 45), (56, 16, 8, 17), (80, 45, 21, 45),
        286463765235342098, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w11_1_ok, fun hch hle => rev_w11_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (39, 16, 8, 17)
        simp only [leCap4]; omega
      · change leCap4 m₁ (139, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 31
  · by_cases hc : s₀.1 ≤ 16
    · left
      refine ⟨(56, 16, 8, 17), (139, 45, 21, 45), (16, 16, 8, 17), (139, 31, 15, 31),
        288217761008100907, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w11_0_ok, fun hch hle => rev_w11_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (56, 16, 8, 17)
        simp only [leCap4]; omega
      · change leCap4 m₁ (139, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(39, 16, 8, 17), (139, 45, 21, 45), (56, 16, 8, 17), (139, 31, 15, 31),
        286463765235342098, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w11_1_ok, fun hch hle => rev_w11_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (39, 16, 8, 17)
        simp only [leCap4]; omega
      · change leCap4 m₁ (139, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 94
  · right
    refine ⟨(58, 13, 6, 13), (58, 13, 6, 13), (0, 0, 0, 0), (94, 45, 21, 45),
      260826113631333639, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w11_2_ok, fun hch hle => rev_w11_2_ok hch hle⟩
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
    refine ⟨(58, 13, 6, 13), (58, 13, 6, 13), (0, 0, 0, 0), (139, 34, 17, 34),
      260826113631333639, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w11_2_ok, fun hch hle => rev_w11_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (58, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (58, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(44, 10, 5, 10), (44, 10, 5, 10), (0, 0, 0, 0), (139, 45, 21, 45),
    250042630900030476, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w11_3_ok, fun hch hle => rev_w11_3_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (44, 10, 5, 10)
    simp only [leCap4]; omega
  · change leCap4 m₁ (44, 10, 5, 10)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
