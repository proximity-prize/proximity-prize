import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win4)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- 70.20 middle-window cover for win4 [1401, 1600] using
5-bucket Tier-B2 reverse cofactor stripping across stages 3..9 and
separate static/moving degree budgets. -/

private def moving_w4_0 := movingWindow win4 (77, 24, 12, 24) (200, 65, 31, 65)

private theorem guards_w4_0_ok : reverseGuardsBool moving_w4_0 = true := by decide +kernel

private def data_w4_0_n0 : FastRevData :=
  { B := 401954065308423964, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 687435485808845, c11 := 22359634137794, c12 := 486751393013217, c13 := 3005325303632799, c14 := 1255725076, m00 := 0, m01 := 210939936965, m02 := 1510115805189, m03 := 12842158517247, m04 := 3156272, m10 := 210939936965, m11 := -58839858974481, m12 := 0, m13 := 58628919037517, m14 := 54, m20 := 1510115805189, m21 := 0, m22 := -144452270914713, m23 := 71471077554763, m24 := 1428618, m30 := 12842158517247, m31 := 58628919037517, m32 := 71471077554763, m33 := -71471077554762, m34 := 14609716, m40 := 3156272, m41 := 54, m42 := 1428618, m43 := 14609716, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7619968231640967, EB2 := 619911436164371, p0 := ⟨0, 78, 270481889888725, 55, 144147771411316, 54, 106563465361371, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨1476592546889, 25, 61480028315932, 17, 0, 17, 0, 16, 0, 14, 81691082063618, 9, 0, 8, 0, 7⟩, p2 := ⟨190607405485322, 11, 0, 7, 918576399423485, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 992709010694032, 17, 195361615870551, 17, 725580169698309, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private def tight_w4_0_n0 : FastRevData :=
  { B := 401954065308423964, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 687435485808845, c11 := 22359634137794, c12 := 486751393013217, c13 := 3005325303632799, c14 := 1255725076, m00 := 0, m01 := 210939936965, m02 := 1506652549892, m03 := 12545842871371, m04 := 3041613, m10 := 210939936965, m11 := -59015730297273, m12 := 0, m13 := 58804790360309, m14 := 54, m20 := 1506652549892, m21 := 0, m22 := -144207919013250, m23 := 71350633231680, m24 := 1424634, m30 := 12545842871371, m31 := 58804790360309, m32 := 71350633231680, m33 := -71350633231679, m34 := 14337827, m40 := 3041613, m41 := 54, m42 := 1424634, m43 := 14337827, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7619968231640967, EB2 := 619911436164371, p0 := ⟨0, 78, 270481889888725, 55, 144147771411316, 54, 106563465361371, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨1476592546889, 25, 61480028315932, 17, 0, 17, 0, 16, 0, 14, 81691082063618, 9, 0, 8, 0, 7⟩, p2 := ⟨190607405485322, 11, 0, 7, 918576399423485, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 992709010694032, 17, 195361615870551, 17, 725580169698309, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private theorem hdata_w4_0_n0 : mkFastRevDataN2 { moving_w4_0 with tight := false } 0 = data_w4_0_n0 := by decide +kernel

private theorem htight_w4_0_n0 : mkFastRevDataN2 { moving_w4_0 with tight := true } 0 = tight_w4_0_n0 := by decide +kernel

private theorem rev_w4_0_n0_lo :
    checkBoxFuel data_w4_0_n0 332236094359824393 23 0 data_w4_0_n0.u1d 0 data_w4_0_n0.u1t 0 (cutLevel moving_w4_0 - 1) 0 data_w4_0_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_0_n0_hi :
    checkBoxFuel tight_w4_0_n0 332236094359824393 23 0 tight_w4_0_n0.u1d 0 tight_w4_0_n0.u1t (max 0 (cutLevel moving_w4_0)) tight_w4_0_n0.u1u 0 tight_w4_0_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_0_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w4_0) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_0.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w4_0 Xstar) n2 Xstar ≤ 332236094359824393 := by
  have hmax : maxN2 moving_w4_0 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w4_0) (n2 := 0) hdata_w4_0_n0 htight_w4_0_n0 rev_w4_0_n0_lo rev_w4_0_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w4_1 := movingWindow win4 (77, 24, 12, 24) (129, 35, 17, 35)

private theorem guards_w4_1_ok : reverseGuardsBool moving_w4_1 = true := by decide +kernel

private def data_w4_1_n0 : FastRevData :=
  { B := 325230747379705006, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 649935163001827, c11 := 22359634137794, c12 := 438155839493323, c13 := 2864811008734323, c14 := 1157911109, m00 := 0, m01 := 210939936965, m02 := 1241646794508, m03 := 12215730825657, m04 := 2882749, m10 := 210939936965, m11 := -56244658537897, m12 := 0, m13 := 56033718600933, m14 := 54, m20 := 1241646794508, m21 := 0, m22 := -137740545647685, m23 := 68249449426589, m24 := 1253171, m30 := 12215730825657, m31 := 56033718600933, m32 := 68249449426589, m33 := -68249449426588, m34 := 13587534, m40 := 2882749, m41 := 54, m42 := 1253171, m43 := 13587534, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7329884851515789, EB2 := 545608711796074, p0 := ⟨0, 78, 253124918660903, 55, 139404776090926, 54, 102089011623806, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨1476592546889, 25, 58884827879348, 17, 0, 17, 0, 16, 0, 14, 79095860761721, 9, 0, 8, 0, 7⟩, p2 := ⟨178218349864299, 11, 0, 7, 876468755019533, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 936703522772518, 17, 187844359303529, 17, 699449279910052, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private def tight_w4_1_n0 : FastRevData :=
  { B := 325230747379705006, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 649935163001827, c11 := 22359634137794, c12 := 438155839493323, c13 := 2864811008734323, c14 := 1157911109, m00 := 0, m01 := 210939936965, m02 := 1238183539211, m03 := 11919415179782, m04 := 2778067, m10 := 210939936965, m11 := -56420529860689, m12 := 0, m13 := 56209589923725, m14 := 54, m20 := 1238183539211, m21 := 0, m22 := -137496193746221, m23 := 68129005103506, m24 := 1249676, m30 := 11919415179782, m31 := 56209589923725, m32 := 68129005103506, m33 := -68129005103505, m34 := 13331087, m40 := 2778067, m41 := 54, m42 := 1249676, m43 := 13331087, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7329884851515789, EB2 := 545608711796074, p0 := ⟨0, 78, 253124918660903, 55, 139404776090926, 54, 102089011623806, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨1476592546889, 25, 58884827879348, 17, 0, 17, 0, 16, 0, 14, 79095860761721, 9, 0, 8, 0, 7⟩, p2 := ⟨178218349864299, 11, 0, 7, 876468755019533, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 936703522772518, 17, 187844359303529, 17, 699449279910052, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private theorem hdata_w4_1_n0 : mkFastRevDataN2 { moving_w4_1 with tight := false } 0 = data_w4_1_n0 := by decide +kernel

private theorem htight_w4_1_n0 : mkFastRevDataN2 { moving_w4_1 with tight := true } 0 = tight_w4_1_n0 := by decide +kernel

private theorem rev_w4_1_n0_lo :
    checkBoxFuel data_w4_1_n0 259043703746594137 23 0 data_w4_1_n0.u1d 0 data_w4_1_n0.u1t 0 (cutLevel moving_w4_1 - 1) 0 data_w4_1_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_1_n0_hi :
    checkBoxFuel tight_w4_1_n0 259043703746594137 23 0 tight_w4_1_n0.u1d 0 tight_w4_1_n0.u1t (max 0 (cutLevel moving_w4_1)) tight_w4_1_n0.u1u 0 tight_w4_1_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_1_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w4_1) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_1.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w4_1 Xstar) n2 Xstar ≤ 259043703746594137 := by
  have hmax : maxN2 moving_w4_1 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w4_1) (n2 := 0) hdata_w4_1_n0 htight_w4_1_n0 rev_w4_1_n0_lo rev_w4_1_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w4_2 := movingWindow (reuseWindow win4) (74, 18, 9, 18) (74, 18, 9, 18)

private theorem guards_w4_2_ok : reverseGuardsBool moving_w4_2 = true := by decide +kernel

private def data_w4_2_n0 : FastRevData :=
  { B := 291142625484119363, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 581881959792881, c11 := 37943621041598, c12 := 439499159578843, c13 := 2716891454407555, c14 := 140439111, m00 := 0, m01 := 357958680911, m02 := 1236463988741, m03 := 10710812541014, m04 := 311476, m10 := 357958680911, m11 := -58408828689137, m12 := 0, m13 := 58050870008227, m14 := 57, m20 := 1236463988741, m21 := 0, m22 := -138759829087221, m23 := 68761682549241, m24 := 179157, m30 := 10710812541014, m31 := 58050870008227, m32 := 68761682549241, m33 := -68761682549240, m34 := 1754509, m40 := 311476, m41 := 57, m42 := 179157, m43 := 1754509, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6678270624723424, EB2 := 338799386372068, p0 := ⟨0, 78, 222284915224270, 55, 128226950879867, 54, 94929788143671, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨2505724476074, 25, 65471022755481, 17, 0, 17, 0, 16, 0, 14, 84114951470114, 9, 0, 8, 0, 7⟩, p2 := ⟨179617287185209, 11, 0, 7, 879453066076067, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 886443091335802, 17, 168995418665272, 17, 676822608126615, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private def tight_w4_2_n0 : FastRevData :=
  { B := 291142625484119363, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 581881959792881, c11 := 37943621041598, c12 := 439499159578843, c13 := 2716891454407555, c14 := 140439111, m00 := 0, m01 := 357958680911, m02 := 1233027584126, m03 := 10416952218641, m04 := 299616, m10 := 357958680911, m11 := -58583178495477, m12 := 0, m13 := 58225219814567, m14 := 57, m20 := 1233027584126, m21 := 0, m22 := -138517371650538, m23 := 68642172033207, m24 := 178659, m30 := 10416952218641, m31 := 58225219814567, m32 := 68642172033207, m33 := -68642172033206, m34 := 1715429, m40 := 299616, m41 := 57, m42 := 178659, m43 := 1715429, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6678270624723424, EB2 := 338799386372068, p0 := ⟨0, 78, 222284915224270, 55, 128226950879867, 54, 94929788143671, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨2505724476074, 25, 65471022755481, 17, 0, 17, 0, 16, 0, 14, 84114951470114, 9, 0, 8, 0, 7⟩, p2 := ⟨179617287185209, 11, 0, 7, 879453066076067, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 886443091335802, 17, 168995418665272, 17, 676822608126615, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private theorem hdata_w4_2_n0 : mkFastRevDataN2 { moving_w4_2 with tight := false } 0 = data_w4_2_n0 := by decide +kernel

private theorem htight_w4_2_n0 : mkFastRevDataN2 { moving_w4_2 with tight := true } 0 = tight_w4_2_n0 := by decide +kernel

private theorem rev_w4_2_n0_lo :
    checkBoxFuel data_w4_2_n0 236093471783858356 23 0 data_w4_2_n0.u1d 0 data_w4_2_n0.u1t 0 (cutLevel moving_w4_2 - 1) 0 data_w4_2_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_2_n0_hi :
    checkBoxFuel tight_w4_2_n0 236093471783858356 23 0 tight_w4_2_n0.u1d 0 tight_w4_2_n0.u1t (max 0 (cutLevel moving_w4_2)) tight_w4_2_n0.u1u 0 tight_w4_2_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_2_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w4_2) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_2.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w4_2 Xstar) n2 Xstar ≤ 236093471783858356 := by
  have hmax : maxN2 moving_w4_2 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w4_2) (n2 := 0) hdata_w4_2_n0 htight_w4_2_n0 rev_w4_2_n0_lo rev_w4_2_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w4_3 := movingWindow (reuseWindow win4) (100, 12, 6, 12) (100, 12, 6, 12)

private theorem guards_w4_3_ok : reverseGuardsBool moving_w4_3 = true := by decide +kernel

private def data_w4_3_n0 : FastRevData :=
  { B := 289077260386374299, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 502638220028943, c11 := 37943621527230, c12 := 502193381541331, c13 := 2907147551558436, c14 := 134384397, m00 := 0, m01 := 357958680911, m02 := 1239215797124, m03 := 9124706640317, m04 := 197064, m10 := 357958680911, m11 := -75576687004436, m12 := 0, m13 := 75218728323526, m14 := 89, m20 := 1239215797124, m21 := 0, m22 := -169926085724807, m23 := 84343434963843, m24 := 259665, m30 := 9124706640317, m31 := 75218728323526, m32 := 84343434963843, m33 := -84343434963842, m34 := 1953316, m40 := 197064, m41 := 89, m42 := 259665, m43 := 1953316, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6570237822266562, EB2 := 254251457720009, p0 := ⟨0, 78, 186083072386751, 55, 115349301093738, 54, 86904999953353, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨2505732172746, 25, 82579119137954, 17, 0, 17, 0, 16, 0, 14, 101197718365041, 9, 0, 8, 0, 7⟩, p2 := ⟨225646077355747, 11, 0, 7, 1005377937154833, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 980664806442929, 17, 150782127043060, 17, 730155093316286, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private def tight_w4_3_n0 : FastRevData :=
  { B := 289077260386374299, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 502638220028943, c11 := 37943621527230, c12 := 502193381541331, c13 := 2907147551558436, c14 := 134384397, m00 := 0, m01 := 357958680911, m02 := 1235765969054, m03 := 8831310172907, m04 := 189169, m10 := 357958680911, m11 := -75738990005189, m12 := 0, m13 := 75381031324279, m14 := 89, m20 := 1235765969054, m21 := 0, m22 := -169660448963423, m23 := 84212341497185, m24 := 258942, m30 := 8831310172907, m31 := 75381031324279, m32 := 84212341497185, m33 := -84212341497184, m34 := 1894009, m40 := 189169, m41 := 89, m42 := 258942, m43 := 1894009, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6570237822266562, EB2 := 254251457720009, p0 := ⟨0, 78, 186083072386751, 55, 115349301093738, 54, 86904999953353, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨2505732172746, 25, 82579119137954, 17, 0, 17, 0, 16, 0, 14, 101197718365041, 9, 0, 8, 0, 7⟩, p2 := ⟨225646077355747, 11, 0, 7, 1005377937154833, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 980664806442929, 17, 150782127043060, 17, 730155093316286, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private theorem hdata_w4_3_n0 : mkFastRevDataN2 { moving_w4_3 with tight := false } 0 = data_w4_3_n0 := by decide +kernel

private theorem htight_w4_3_n0 : mkFastRevDataN2 { moving_w4_3 with tight := true } 0 = tight_w4_3_n0 := by decide +kernel

private theorem rev_w4_3_n0_lo :
    checkBoxFuel data_w4_3_n0 230921494550910332 23 0 data_w4_3_n0.u1d 0 data_w4_3_n0.u1t 0 (cutLevel moving_w4_3 - 1) 0 data_w4_3_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_3_n0_hi :
    checkBoxFuel tight_w4_3_n0 230921494550910332 23 0 tight_w4_3_n0.u1d 0 tight_w4_3_n0.u1t (max 0 (cutLevel moving_w4_3)) tight_w4_3_n0.u1u 0 tight_w4_3_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_3_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w4_3) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_3.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w4_3 Xstar) n2 Xstar ≤ 230921494550910332 := by
  have hmax : maxN2 moving_w4_3 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w4_3) (n2 := 0) hdata_w4_3_n0 htight_w4_3_n0 rev_w4_3_n0_lo rev_w4_3_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w4_4 := movingWindow (reuseWindow win4) (74, 12, 6, 12) (74, 12, 6, 12)

private theorem guards_w4_4_ok : reverseGuardsBool moving_w4_4 = true := by decide +kernel

private def data_w4_4_n0 : FastRevData :=
  { B := 265999231066566406, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 500545790474013, c11 := 37943621132654, c12 := 444718033069405, c13 := 2577993773030391, c14 := 110151948, m00 := 0, m01 := 357958680911, m02 := 1232128212606, m03 := 9086118680168, m04 := 195937, m10 := 357958680911, m11 := -61482376600928, m12 := 0, m13 := 61124417920018, m14 := 63, m20 := 1232128212606, m21 := 0, m22 := -141653201412974, m23 := 70210536600185, m24 := 186769, m30 := 9086118680168, m31 := 61124417920018, m32 := 70210536600185, m33 := -70210536600184, m34 := 1505742, m40 := 195937, m41 := 63, m42 := 186769, m43 := 1505742, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6222330993454904, EB2 := 248162481556493, p0 := ⟨0, 78, 185397251823157, 55, 114795620651671, 54, 86471095822971, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨2505725919200, 25, 68549065993690, 17, 0, 17, 0, 16, 0, 14, 87103745082696, 9, 0, 8, 0, 7⟩, p2 := ⟨184022641940194, 11, 0, 7, 889914922138793, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 840535939302222, 17, 148860678404554, 17, 657179001022339, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private def tight_w4_4_n0 : FastRevData :=
  { B := 265999231066566406, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 500545790474013, c11 := 37943621132654, c12 := 444718033069405, c13 := 2577993773030391, c14 := 110151948, m00 := 0, m01 := 357958680911, m02 := 1228705231447, m03 := 8794437432074, m04 := 188089, m10 := 357958680911, m11 := -61653873177220, m12 := 0, m13 := 61295914496310, m14 := 63, m20 := 1228705231447, m21 := 0, m22 := -141409409088214, m23 := 70090351928384, m24 := 186250, m30 := 8794437432074, m31 := 61295914496310, m32 := 70090351928384, m33 := -70090351928383, m34 := 1463822, m40 := 188089, m41 := 63, m42 := 186250, m43 := 1463822, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6222330993454904, EB2 := 248162481556493, p0 := ⟨0, 78, 185397251823157, 55, 114795620651671, 54, 86471095822971, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨2505725919200, 25, 68549065993690, 17, 0, 17, 0, 16, 0, 14, 87103745082696, 9, 0, 8, 0, 7⟩, p2 := ⟨184022641940194, 11, 0, 7, 889914922138793, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 840535939302222, 17, 148860678404554, 17, 657179001022339, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private theorem hdata_w4_4_n0 : mkFastRevDataN2 { moving_w4_4 with tight := false } 0 = data_w4_4_n0 := by decide +kernel

private theorem htight_w4_4_n0 : mkFastRevDataN2 { moving_w4_4 with tight := true } 0 = tight_w4_4_n0 := by decide +kernel

private theorem rev_w4_4_n0_lo :
    checkBoxFuel data_w4_4_n0 216072374437083801 23 0 data_w4_4_n0.u1d 0 data_w4_4_n0.u1t 0 (cutLevel moving_w4_4 - 1) 0 data_w4_4_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_4_n0_hi :
    checkBoxFuel tight_w4_4_n0 216072374437083801 23 0 tight_w4_4_n0.u1d 0 tight_w4_4_n0.u1t (max 0 (cutLevel moving_w4_4)) tight_w4_4_n0.u1u 0 tight_w4_4_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_4_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w4_4) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_4.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w4_4 Xstar) n2 Xstar ≤ 216072374437083801 := by
  have hmax : maxN2 moving_w4_4 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w4_4) (n2 := 0) hdata_w4_4_n0 htight_w4_4_n0 rev_w4_4_n0_lo rev_w4_4_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w4_5 := movingWindow (reuseWindow win4) (49, 25, 12, 25) (49, 25, 12, 25)

private theorem guards_w4_5_ok : reverseGuardsBool moving_w4_5 = true := by decide +kernel

private def data_w4_5_n0 : FastRevData :=
  { B := 296130403367881864, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 673631327943521, c11 := 37943620555966, c12 := 448090486253580, c13 := 2528211510598970, c14 := 148222180, m00 := 0, m01 := 357958680911, m02 := 1768206119734, m03 := 12301154287677, m04 := 457220, m10 := 357958680911, m11 := -41285813664262, m12 := 0, m13 := 40927854983352, m14 := 25, m20 := 1768206119734, m21 := 0, m22 := -108226224661789, m23 := 53229009271029, m24 := 200003, m30 := 12301154287677, m31 := 40927854983352, m32 := 53229009271029, m33 := -53229009271028, m34 := 1445893, m40 := 457220, m41 := 25, m42 := 200003, m43 := 1445893, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6898033277168344, EB2 := 436960978116656, p0 := ⟨0, 78, 264379178268654, 55, 140675642451231, 54, 105713307925741, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨2505716779402, 25, 48404834401157, 17, 0, 17, 0, 16, 0, 14, 67089391029321, 9, 0, 8, 0, 7⟩, p2 := ⟨138599973158106, 11, 0, 7, 787120867688872, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 792724023328870, 17, 187279456394796, 17, 623985080593717, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private def tight_w4_5_n0 : FastRevData :=
  { B := 296130403367881864, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 673631327943521, c11 := 37943620555966, c12 := 448090486253580, c13 := 2528211510598970, c14 := 148222180, m00 := 0, m01 := 357958680911, m02 := 1764387892384, m03 := 12006539268804, m04 := 440699, m10 := 357958680911, m11 := -41471991026414, m12 := 0, m13 := 41114032345504, m14 := 25, m20 := 1764387892384, m21 := 0, m22 := -108005531120998, m23 := 53120571614308, m24 := 199447, m30 := 12006539268804, m31 := 41114032345504, m32 := 53120571614308, m33 := -53120571614307, m34 := 1427231, m40 := 440699, m41 := 25, m42 := 199447, m43 := 1427231, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6898033277168344, EB2 := 436960978116656, p0 := ⟨0, 78, 264379178268654, 55, 140675642451231, 54, 105713307925741, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨2505716779402, 25, 48404834401157, 17, 0, 17, 0, 16, 0, 14, 67089391029321, 9, 0, 8, 0, 7⟩, p2 := ⟨138599973158106, 11, 0, 7, 787120867688872, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 792724023328870, 17, 187279456394796, 17, 623985080593717, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private theorem hdata_w4_5_n0 : mkFastRevDataN2 { moving_w4_5 with tight := false } 0 = data_w4_5_n0 := by decide +kernel

private theorem htight_w4_5_n0 : mkFastRevDataN2 { moving_w4_5 with tight := true } 0 = tight_w4_5_n0 := by decide +kernel

private theorem rev_w4_5_n0_lo :
    checkBoxFuel data_w4_5_n0 235286167694874555 23 0 data_w4_5_n0.u1d 0 data_w4_5_n0.u1t 0 (cutLevel moving_w4_5 - 1) 0 data_w4_5_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_5_n0_hi :
    checkBoxFuel tight_w4_5_n0 235286167694874555 23 0 tight_w4_5_n0.u1d 0 tight_w4_5_n0.u1t (max 0 (cutLevel moving_w4_5)) tight_w4_5_n0.u1u 0 tight_w4_5_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_5_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w4_5) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_5.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w4_5 Xstar) n2 Xstar ≤ 235286167694874555 := by
  have hmax : maxN2 moving_w4_5 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w4_5) (n2 := 0) hdata_w4_5_n0 htight_w4_5_n0 rev_w4_5_n0_lo rev_w4_5_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w4_6 := movingWindow (reuseWindow win4) (24, 24, 12, 25) (24, 24, 12, 25)

private theorem guards_w4_6_ok : reverseGuardsBool moving_w4_6 = true := by decide +kernel

private def data_w4_6_n0 : FastRevData :=
  { B := 272076403388900633, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 675214411121961, c11 := 113154241531910, c12 := 415581177532346, c13 := 2132335133617918, c14 := 119479073, m00 := 0, m01 := 1067483923435, m02 := 1936727046953, m03 := 11545773029584, m04 := 450804, m10 := 1067483923435, m11 := -29020406542575, m12 := 0, m13 := 27952922619141, m14 := 62313, m20 := 1936727046953, m21 := 0, m22 := -80934118344400, m23 := 39498695648725, m24 := 111867, m30 := 11545773029584, m31 := 27952922619141, m32 := 39498695648725, m33 := -39498695648724, m34 := 869305, m40 := 450804, m41 := 62313, m42 := 111867, m43 := 869305, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6598393111763508, EB2 := 439073934924765, p0 := ⟨0, 78, 264834538382674, 55, 140537053293333, 54, 106074045567874, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨7483964128511, 25, 57474254045730, 17, 0, 17, 5494805188906, 16, 0, 14, 41449121215572, 9, 0, 8, 0, 7⟩, p2 := ⟨100352640296895, 11, 0, 7, 685175393759669, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 629363504636876, 17, 176860101526900, 17, 541549540078447, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private def tight_w4_6_n0 : FastRevData :=
  { B := 272076403388900633, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 675214411121961, c11 := 113154241531910, c12 := 415581177532346, c13 := 2132335133617918, c14 := 119479073, m00 := 0, m01 := 1067483923435, m02 := 1933344336160, m03 := 11253141699139, m04 := 434405, m10 := 1067483923435, m11 := -29215315116798, m12 := 0, m13 := 28147831193364, m14 := 62747, m20 := 1933344336160, m21 := 0, m22 := -80735290121164, m23 := 39400972892503, m24 := 111559, m30 := 11253141699139, m31 := 28147831193364, m32 := 39400972892503, m33 := -39400972892502, m34 := 866909, m40 := 434405, m41 := 62747, m42 := 111559, m43 := 866909, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6598393111763508, EB2 := 439073934924765, p0 := ⟨0, 78, 264834538382674, 55, 140537053293333, 54, 106074045567874, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨7483964128511, 25, 57474254045730, 17, 0, 17, 5494805188906, 16, 0, 14, 41449121215572, 9, 0, 8, 0, 7⟩, p2 := ⟨100352640296895, 11, 0, 7, 685175393759669, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 629363504636876, 17, 176860101526900, 17, 541549540078447, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private theorem hdata_w4_6_n0 : mkFastRevDataN2 { moving_w4_6 with tight := false } 0 = data_w4_6_n0 := by decide +kernel

private theorem htight_w4_6_n0 : mkFastRevDataN2 { moving_w4_6 with tight := true } 0 = tight_w4_6_n0 := by decide +kernel

private theorem rev_w4_6_n0_lo :
    checkBoxFuel data_w4_6_n0 220660711954579795 23 0 data_w4_6_n0.u1d 0 data_w4_6_n0.u1t 0 (cutLevel moving_w4_6 - 1) 0 data_w4_6_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_6_n0_hi :
    checkBoxFuel tight_w4_6_n0 220660711954579795 23 0 tight_w4_6_n0.u1d 0 tight_w4_6_n0.u1t (max 0 (cutLevel moving_w4_6)) tight_w4_6_n0.u1u 0 tight_w4_6_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_6_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w4_6) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_6.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w4_6 Xstar) n2 Xstar ≤ 220660711954579795 := by
  have hmax : maxN2 moving_w4_6 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w4_6) (n2 := 0) hdata_w4_6_n0 htight_w4_6_n0 rev_w4_6_n0_lo rev_w4_6_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w4_7 := movingWindow (reuseWindow win4) (49, 12, 6, 12) (49, 12, 6, 12)

private theorem guards_w4_7_ok : reverseGuardsBool moving_w4_7 = true := by decide +kernel

private def data_w4_7_n0 : FastRevData :=
  { B := 243876699106079243, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 498548471353398, c11 := 37943620753254, c12 := 389620761914783, c13 := 2262453509864918, c14 := 87109595, m00 := 0, m01 := 357958680911, m02 := 1225362791022, m03 := 9049284718207, m04 := 194861, m10 := 357958680911, m11 := -47970106016264, m12 := 0, m13 := 47612147335354, m14 := 38, m20 := 1225362791022, m21 := 0, m22 := -114548226898142, m23 := 56661432053561, m24 := 117455, m30 := 9049284718207, m31 := 47612147335354, m32 := 56661432053561, m33 := -56661432053560, m34 := 1080160, m40 := 194861, m41 := 38, m42 := 117455, m43 := 1080160, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 5893901592933919, EB2 := 247811477484281, p0 := ⟨0, 78, 184750406255679, 55, 114265916001213, 54, 86063175023115, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨2505719906175, 25, 55098167861632, 17, 0, 17, 0, 16, 0, 14, 73590870307431, 9, 0, 8, 0, 7⟩, p2 := ⟨144108347495418, 11, 0, 7, 779250152463691, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 706209284705023, 17, 147032059737609, 17, 587262995334259, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private def tight_w4_7_n0 : FastRevData :=
  { B := 243876699106079243, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 16939, u1d := 78, u1t := 25, u1u := 11, u1w := 25, u9d := 23, u9t := 7, u9u := 3, u9w := 7, u9a := 81, q1d := 156, q1t := 50, q1u := 23, q1w := 50, A1 := 15176, b00 := 76884343151616, b01 := 0, b02 := 86952530945280, b03 := 326758458394368, b04 := 0, c10 := 498548471353398, c11 := 37943620753254, c12 := 389620761914783, c13 := 2262453509864918, c14 := 87109595, m00 := 0, m01 := 357958680911, m02 := 1221980080229, m03 := 8759317197936, m04 := 187059, m10 := 357958680911, m11 := -48150699220918, m12 := 0, m13 := 47792740540008, m14 := 38, m20 := 1221980080229, m21 := 0, m22 := -114326095556114, m23 := 56552057737943, m24 := 117131, m30 := 8759317197936, m31 := 47792740540008, m32 := 56552057737943, m33 := -56552057737942, m34 := 1054781, m40 := 187059, m41 := 38, m42 := 117131, m43 := 1054781, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 5893901592933919, EB2 := 247811477484281, p0 := ⟨0, 78, 184750406255679, 55, 114265916001213, 54, 86063175023115, 47, 0, 43, 0, 28, 0, 28, 0, 23⟩, p1 := ⟨2505719906175, 25, 55098167861632, 17, 0, 17, 0, 16, 0, 14, 73590870307431, 9, 0, 8, 0, 7⟩, p2 := ⟨144108347495418, 11, 0, 7, 779250152463691, 7, 0, 6, 0, 6, 0, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 706209284705023, 17, 147032059737609, 17, 587262995334259, 16, 0, 14, 0, 9, 0, 8, 0, 7⟩ }

private theorem hdata_w4_7_n0 : mkFastRevDataN2 { moving_w4_7 with tight := false } 0 = data_w4_7_n0 := by decide +kernel

private theorem htight_w4_7_n0 : mkFastRevDataN2 { moving_w4_7 with tight := true } 0 = tight_w4_7_n0 := by decide +kernel

private theorem rev_w4_7_n0_lo :
    checkBoxFuel data_w4_7_n0 196039892355732046 23 0 data_w4_7_n0.u1d 0 data_w4_7_n0.u1t 0 (cutLevel moving_w4_7 - 1) 0 data_w4_7_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_7_n0_hi :
    checkBoxFuel tight_w4_7_n0 196039892355732046 23 0 tight_w4_7_n0.u1d 0 tight_w4_7_n0.u1t (max 0 (cutLevel moving_w4_7)) tight_w4_7_n0.u1u 0 tight_w4_7_n0.u1w = true := by
  decide +kernel

private theorem rev_w4_7_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w4_7) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w4_7.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w4_7 Xstar) n2 Xstar ≤ 196039892355732046 := by
  have hmax : maxN2 moving_w4_7 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w4_7) (n2 := 0) hdata_w4_7_n0 htight_w4_7_n0 rev_w4_7_n0_lo rev_w4_7_n0_hi hch hlb hle
  | _ + 1 => omega

theorem price_w4 : AdaptiveCover win4 274454637009550341 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (77, 24, 12, 24) at h₀
  change leCap4 (addCap4 s₁ m₁) (200, 65, 31, 65) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h_0 : s₁.1 ≤ 70
  · left
    refine ⟨(77, 24, 12, 24), (200, 65, 31, 65), (77, 24, 12, 24), (70, 65, 31, 65),
      332236094359824393, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w4_0_ok, fun hn2 hch hlb hle => rev_w4_0_ok hn2 hch hlb hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (77, 24, 12, 24)
      simp only [leCap4]; omega
    · change leCap4 m₁ (200, 65, 31, 65)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · by_cases h_2 : s₁.2.2.2 ≤ 29
    · left
      refine ⟨(77, 24, 12, 24), (200, 65, 31, 65), (77, 24, 12, 24), (200, 29, 14, 29),
        332236094359824393, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w4_0_ok, fun hn2 hch hlb hle => rev_w4_0_ok hn2 hch hlb hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (77, 24, 12, 24)
        simp only [leCap4]; omega
      · change leCap4 m₁ (200, 65, 31, 65)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · by_cases h_4 : s₁.1 ≤ 99
      · left
        refine ⟨(77, 24, 12, 24), (129, 35, 17, 35), (77, 24, 12, 24), (99, 65, 31, 65),
          259043703746594137, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
          by decide +kernel, guards_w4_1_ok, fun hn2 hch hlb hle => rev_w4_1_ok hn2 hch hlb hle⟩
        · simp only [leCap4]; omega
        · simp only [leCap4]; omega
        · change leCap4 m₀ (77, 24, 12, 24)
          simp only [leCap4]; omega
        · change leCap4 m₁ (129, 35, 17, 35)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      · by_cases h_6 : s₁.2.2.2 ≤ 39
        · left
          refine ⟨(77, 24, 12, 24), (129, 35, 17, 35), (77, 24, 12, 24), (200, 39, 19, 39),
            259043703746594137, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
            by decide +kernel, guards_w4_1_ok, fun hn2 hch hlb hle => rev_w4_1_ok hn2 hch hlb hle⟩
          · simp only [leCap4]; omega
          · simp only [leCap4]; omega
          · change leCap4 m₀ (77, 24, 12, 24)
            simp only [leCap4]; omega
          · change leCap4 m₁ (129, 35, 17, 35)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        · by_cases h_8 : s₁.1 ≤ 150
          · by_cases h_9 : s₁.2.2.2 ≤ 52
            · by_cases h_10 : s₁.1 ≤ 125
              · left
                refine ⟨(77, 24, 12, 24), (129, 35, 17, 35), (77, 24, 12, 24), (125, 52, 26, 52),
                  259043703746594137, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w4_1_ok, fun hn2 hch hlb hle => rev_w4_1_ok hn2 hch hlb hle⟩
                · simp only [leCap4]; omega
                · simp only [leCap4]; omega
                · change leCap4 m₀ (77, 24, 12, 24)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (129, 35, 17, 35)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
              · by_cases h_12 : s₁.2.2.2 ≤ 46
                · left
                  refine ⟨(77, 24, 12, 24), (129, 35, 17, 35), (77, 24, 12, 24), (150, 46, 23, 46),
                    259043703746594137, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w4_1_ok, fun hn2 hch hlb hle => rev_w4_1_ok hn2 hch hlb hle⟩
                  · simp only [leCap4]; omega
                  · simp only [leCap4]; omega
                  · change leCap4 m₀ (77, 24, 12, 24)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (129, 35, 17, 35)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                · right
                  refine ⟨(74, 18, 9, 18), (74, 18, 9, 18), (0, 0, 0, 0), (150, 52, 26, 52),
                    236093471783858356, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w4_2_ok, fun hn2 hch hlb hle => rev_w4_2_ok hn2 hch hlb hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (74, 18, 9, 18)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (74, 18, 9, 18)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
            · by_cases h_15 : s₁.1 ≤ 125
              · right
                refine ⟨(100, 12, 6, 12), (100, 12, 6, 12), (0, 0, 0, 0), (125, 65, 31, 65),
                  230921494550910332, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w4_3_ok, fun hn2 hch hlb hle => rev_w4_3_ok hn2 hch hlb hle⟩
                · exact Koala7014.Bezout4Cap.leCap4_refl _
                · simp only [leCap4]; omega
                · change leCap4 m₁ (100, 12, 6, 12)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (100, 12, 6, 12)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
              · right
                refine ⟨(74, 12, 6, 12), (74, 12, 6, 12), (0, 0, 0, 0), (150, 65, 31, 65),
                  216072374437083801, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w4_4_ok, fun hn2 hch hlb hle => rev_w4_4_ok hn2 hch hlb hle⟩
                · exact Koala7014.Bezout4Cap.leCap4_refl _
                · simp only [leCap4]; omega
                · change leCap4 m₁ (74, 12, 6, 12)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (74, 12, 6, 12)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
          · by_cases h_18 : s₁.2.2.2 ≤ 52
            · by_cases h_19 : s₁.1 ≤ 175
              · right
                refine ⟨(49, 25, 12, 25), (49, 25, 12, 25), (0, 0, 0, 0), (175, 52, 26, 52),
                  235286167694874555, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w4_5_ok, fun hn2 hch hlb hle => rev_w4_5_ok hn2 hch hlb hle⟩
                · exact Koala7014.Bezout4Cap.leCap4_refl _
                · simp only [leCap4]; omega
                · change leCap4 m₁ (49, 25, 12, 25)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (49, 25, 12, 25)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
              · right
                refine ⟨(24, 24, 12, 25), (24, 24, 12, 25), (0, 0, 0, 0), (200, 52, 26, 52),
                  220660711954579795, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w4_6_ok, fun hn2 hch hlb hle => rev_w4_6_ok hn2 hch hlb hle⟩
                · exact Koala7014.Bezout4Cap.leCap4_refl _
                · simp only [leCap4]; omega
                · change leCap4 m₁ (24, 24, 12, 25)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (24, 24, 12, 25)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
            · right
              refine ⟨(49, 12, 6, 12), (49, 12, 6, 12), (0, 0, 0, 0), (200, 65, 31, 65),
                196039892355732046, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w4_7_ok, fun hn2 hch hlb hle => rev_w4_7_ok hn2 hch hlb hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (49, 12, 6, 12)
                simp only [leCap4]; omega
              · change leCap4 m₁ (49, 12, 6, 12)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
