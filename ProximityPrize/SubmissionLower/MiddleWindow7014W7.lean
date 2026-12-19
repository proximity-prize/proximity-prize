import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win7)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- 70.20 middle-window cover for win7 [2191, 2400] using
5-bucket Tier-B2 reverse cofactor stripping across stages 3..9 and
separate static/moving degree budgets. -/

private def moving_w7_0 := movingWindow win7 (63, 19, 9, 19) (162, 52, 25, 52)

private theorem guards_w7_0_ok : reverseGuardsBool moving_w7_0 = true := by decide +kernel

private def data_w7_0_n0 : FastRevData :=
  { B := 354227493945151301, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 26311, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 27, u9t := 8, u9u := 3, u9w := 8, u9a := 205, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 60035, b00 := 77814353250816, b01 := 0, b02 := 88004328081280, b03 := 330711001315968, b04 := 0, c10 := 691918001711513, c11 := 19157184249558, c12 := 672822723762193, c13 := 3031621297150309, c14 := 898502761, m00 := 0, m01 := 172587221153, m02 := 2248116273354, m03 := 12378026375357, m04 := 2165970, m10 := 172587221153, m11 := -59840754787837, m12 := 0, m13 := 59668167566685, m14 := 45, m20 := 2248116273354, m21 := 0, m22 := -146340504157435, m23 := 72046193942042, m24 := 1725528, m30 := 12378026375357, m31 := 59668167566685, m32 := 72046193942042, m33 := -72046193942041, m34 := 9959338, m40 := 2165970, m41 := 45, m42 := 1725528, m43 := 9959338, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8534839330151885, EB2 := 766641855817537, p0 := ⟨0, 81, 4147529713978, 58, 337446188047550, 47, 114396450500440, 46, 0, 42, 0, 37, 0, 29, 0, 27⟩, p1 := ⟨1725900006230, 25, 1380668005459, 18, 59168283301795, 15, 5384955125935, 15, 3534948373609, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 911570997340330, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 5978311091173, 18, 1238823518594667, 15, 191231531169070, 15, 299276999769700, 14, 0, 11, 0, 9, 0, 8⟩ }

private def tight_w7_0_n0 : FastRevData :=
  { B := 354227493945151301, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 26311, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 27, u9t := 8, u9u := 3, u9w := 8, u9a := 205, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 60035, b00 := 77814353250816, b01 := 0, b02 := 88004328081280, b03 := 330711001315968, b04 := 0, c10 := 691918001711513, c11 := 19157184249558, c12 := 672822723762193, c13 := 3031621297150309, c14 := 898502761, m00 := 0, m01 := 172587221153, m02 := 2242695112454, m03 := 11999454072441, m04 := 2084464, m10 := 172587221153, m11 := -60068520251156, m12 := 0, m13 := 59895933030004, m14 := 45, m20 := 2242695112454, m21 := 0, m22 := -146033469317340, m23 := 71895387102444, m24 := 1720723, m30 := 11999454072441, m31 := 59895933030004, m32 := 71895387102444, m33 := -71895387102443, m34 := 9760874, m40 := 2084464, m41 := 45, m42 := 1720723, m43 := 9760874, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8534839330151885, EB2 := 766641855817537, p0 := ⟨0, 81, 4147529713978, 58, 337446188047550, 47, 114396450500440, 46, 0, 42, 0, 37, 0, 29, 0, 27⟩, p1 := ⟨1725900006230, 25, 1380668005459, 18, 59168283301795, 15, 5384955125935, 15, 3534948373609, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 911570997340330, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 5978311091173, 18, 1238823518594667, 15, 191231531169070, 15, 299276999769700, 14, 0, 11, 0, 9, 0, 8⟩ }

private theorem hdata_w7_0_n0 : mkFastRevDataN2 { moving_w7_0 with tight := false } 0 = data_w7_0_n0 := by decide +kernel

private theorem htight_w7_0_n0 : mkFastRevDataN2 { moving_w7_0 with tight := true } 0 = tight_w7_0_n0 := by decide +kernel

private theorem rev_w7_0_n0_lo :
    checkBoxFuel data_w7_0_n0 300639098321774959 23 0 data_w7_0_n0.u1d 0 data_w7_0_n0.u1t 0 (cutLevel moving_w7_0 - 1) 0 data_w7_0_n0.u1w = true := by
  decide +kernel

private theorem rev_w7_0_n0_hi :
    checkBoxFuel tight_w7_0_n0 300639098321774959 23 0 tight_w7_0_n0.u1d 0 tight_w7_0_n0.u1t (max 0 (cutLevel moving_w7_0)) tight_w7_0_n0.u1u 0 tight_w7_0_n0.u1w = true := by
  decide +kernel

private theorem rev_w7_0_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w7_0) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w7_0.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w7_0 Xstar) n2 Xstar ≤ 300639098321774959 := by
  have hmax : maxN2 moving_w7_0 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w7_0) (n2 := 0) hdata_w7_0_n0 htight_w7_0_n0 rev_w7_0_n0_lo rev_w7_0_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w7_1 := movingWindow win7 (63, 19, 9, 19) (90, 23, 11, 23)

private theorem guards_w7_1_ok : reverseGuardsBool moving_w7_1 = true := by decide +kernel

private def data_w7_1_n0 : FastRevData :=
  { B := 309485358899286987, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 26311, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 27, u9t := 8, u9u := 3, u9w := 8, u9a := 205, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 60035, b00 := 77814353250816, b01 := 0, b02 := 88004328081280, b03 := 330711001315968, b04 := 0, c10 := 668318017668875, c11 := 19157184249558, c12 := 663234148055862, c13 := 2936166028210059, c14 := 776929493, m00 := 0, m01 := 172587221153, m02 := 2248116273354, m03 := 11915663079185, m04 := 1841894, m10 := 172587221153, m11 := -58387612999870, m12 := 0, m13 := 58215025778718, m14 := 45, m20 := 2248116273354, m21 := 0, m22 := -142509493989158, m23 := 70130688857903, m24 := 1541464, m30 := 11915663079185, m31 := 58215025778718, m32 := 70130688857903, m33 := -70130688857902, m34 := 8687977, m40 := 1841894, m41 := 45, m42 := 1541464, m43 := 8687977, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8333260932196565, EB2 := 704110485756910, p0 := ⟨0, 81, 1467696183, 58, 328665116780259, 47, 111622286831375, 46, 0, 42, 0, 37, 0, 29, 0, 27⟩, p1 := ⟨1725900006230, 25, 1380668005459, 18, 57715141513827, 15, 5384955125936, 15, 3534948373609, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 896257714608968, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 0, 18, 1200093366022998, 15, 186211691778376, 15, 291812202542167, 14, 0, 11, 0, 9, 0, 8⟩ }

private def tight_w7_1_n0 : FastRevData :=
  { B := 309485358899286987, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 26311, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 27, u9t := 8, u9u := 3, u9w := 8, u9a := 205, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 60035, b00 := 77814353250816, b01 := 0, b02 := 88004328081280, b03 := 330711001315968, b04 := 0, c10 := 668318017668875, c11 := 19157184249558, c12 := 663234148055862, c13 := 2936166028210059, c14 := 776929493, m00 := 0, m01 := 172587221153, m02 := 2242695112454, m03 := 11537090776269, m04 := 1772568, m10 := 172587221153, m11 := -58615378463189, m12 := 0, m13 := 58442791242037, m14 := 45, m20 := 2242695112454, m21 := 0, m22 := -142202459149063, m23 := 69979882018306, m24 := 1537172, m30 := 11537090776269, m31 := 58442791242037, m32 := 69979882018306, m33 := -69979882018305, m34 := 8509776, m40 := 1772568, m41 := 45, m42 := 1537172, m43 := 8509776, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8333260932196565, EB2 := 704110485756910, p0 := ⟨0, 81, 1467696183, 58, 328665116780259, 47, 111622286831375, 46, 0, 42, 0, 37, 0, 29, 0, 27⟩, p1 := ⟨1725900006230, 25, 1380668005459, 18, 57715141513827, 15, 5384955125936, 15, 3534948373609, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 896257714608968, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 0, 18, 1200093366022998, 15, 186211691778376, 15, 291812202542167, 14, 0, 11, 0, 9, 0, 8⟩ }

private theorem hdata_w7_1_n0 : mkFastRevDataN2 { moving_w7_1 with tight := false } 0 = data_w7_1_n0 := by decide +kernel

private theorem htight_w7_1_n0 : mkFastRevDataN2 { moving_w7_1 with tight := true } 0 = tight_w7_1_n0 := by decide +kernel

private theorem rev_w7_1_n0_lo :
    checkBoxFuel data_w7_1_n0 257699616786390878 23 0 data_w7_1_n0.u1d 0 data_w7_1_n0.u1t 0 (cutLevel moving_w7_1 - 1) 0 data_w7_1_n0.u1w = true := by
  decide +kernel

private theorem rev_w7_1_n0_hi :
    checkBoxFuel tight_w7_1_n0 257699616786390878 23 0 tight_w7_1_n0.u1d 0 tight_w7_1_n0.u1t (max 0 (cutLevel moving_w7_1)) tight_w7_1_n0.u1u 0 tight_w7_1_n0.u1w = true := by
  decide +kernel

private theorem rev_w7_1_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w7_1) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w7_1.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w7_1 Xstar) n2 Xstar ≤ 257699616786390878 := by
  have hmax : maxN2 moving_w7_1 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w7_1) (n2 := 0) hdata_w7_1_n0 htight_w7_1_n0 rev_w7_1_n0_lo rev_w7_1_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w7_2 := movingWindow (reuseWindow win7) (62, 14, 7, 14) (62, 14, 7, 14)

private theorem guards_w7_2_ok : reverseGuardsBool moving_w7_2 = true := by decide +kernel

private def data_w7_2_n0 : FastRevData :=
  { B := 302862325492378131, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 26311, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 27, u9t := 8, u9u := 3, u9w := 8, u9a := 205, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 60035, b00 := 77814353250816, b01 := 0, b02 := 88004328081280, b03 := 330711001315968, b04 := 0, c10 := 639417086628646, c11 := 37841349209444, c12 := 618260623395001, c13 := 2981568002059900, c14 := 143530022, m00 := 0, m01 := 340913029439, m02 := 1764093978633, m03 := 11400753249110, m04 := 298908, m10 := 340913029439, m11 := -63547908422831, m12 := 0, m13 := 63206995393393, m14 := 49, m20 := 1764093978633, m21 := 0, m22 := -150979591263634, m23 := 74607748642502, m24 := 213495, m30 := 11400753249110, m31 := 63206995393393, m32 := 74607748642502, m33 := -74607748642501, m34 := 1768513, m40 := 298908, m41 := 49, m42 := 213495, m43 := 1768513, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8082555709102521, EB2 := 617676765327757, p0 := ⟨0, 81, 0, 58, 312578032832944, 47, 109612366972189, 46, 0, 42, 0, 37, 0, 29, 0, 27⟩, p1 := ⟨3409160559730, 25, 2727271826079, 18, 66924129594735, 15, 7905905905047, 15, 5548832152923, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 893945054230001, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 1619501563184, 18, 1236085501324147, 15, 173387473931481, 15, 290052734734822, 14, 0, 11, 0, 9, 0, 8⟩ }

private def tight_w7_2_n0 : FastRevData :=
  { B := 302862325492378131, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 26311, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 27, u9t := 8, u9u := 3, u9w := 8, u9a := 205, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 60035, b00 := 77814353250816, b01 := 0, b02 := 88004328081280, b03 := 330711001315968, b04 := 0, c10 := 639417086628646, c11 := 37841349209444, c12 := 618260623395001, c13 := 2981568002059900, c14 := 143530022, m00 := 0, m01 := 340913029439, m02 := 1759165652929, m03 := 11024279023889, m04 := 287235, m10 := 340913029439, m11 := -63772590216375, m12 := 0, m13 := 63431677186937, m14 := 49, m20 := 1759165652929, m21 := 0, m22 := -150671078074578, m23 := 74455956210825, m24 := 212899, m30 := 11024279023889, m31 := 63431677186937, m32 := 74455956210825, m33 := -74455956210824, m34 := 1726412, m40 := 287235, m41 := 49, m42 := 212899, m43 := 1726412, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8082555709102521, EB2 := 617676765327757, p0 := ⟨0, 81, 0, 58, 312578032832944, 47, 109612366972189, 46, 0, 42, 0, 37, 0, 29, 0, 27⟩, p1 := ⟨3409160559730, 25, 2727271826079, 18, 66924129594735, 15, 7905905905047, 15, 5548832152923, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 893945054230001, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 1619501563184, 18, 1236085501324147, 15, 173387473931481, 15, 290052734734822, 14, 0, 11, 0, 9, 0, 8⟩ }

private theorem hdata_w7_2_n0 : mkFastRevDataN2 { moving_w7_2 with tight := false } 0 = data_w7_2_n0 := by decide +kernel

private theorem htight_w7_2_n0 : mkFastRevDataN2 { moving_w7_2 with tight := true } 0 = tight_w7_2_n0 := by decide +kernel

private theorem rev_w7_2_n0_lo :
    checkBoxFuel data_w7_2_n0 251274314818341946 23 0 data_w7_2_n0.u1d 0 data_w7_2_n0.u1t 0 (cutLevel moving_w7_2 - 1) 0 data_w7_2_n0.u1w = true := by
  decide +kernel

private theorem rev_w7_2_n0_hi :
    checkBoxFuel tight_w7_2_n0 251274314818341946 23 0 tight_w7_2_n0.u1d 0 tight_w7_2_n0.u1t (max 0 (cutLevel moving_w7_2)) tight_w7_2_n0.u1u 0 tight_w7_2_n0.u1w = true := by
  decide +kernel

private theorem rev_w7_2_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w7_2) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w7_2.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w7_2 Xstar) n2 Xstar ≤ 251274314818341946 := by
  have hmax : maxN2 moving_w7_2 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w7_2) (n2 := 0) hdata_w7_2_n0 htight_w7_2_n0 rev_w7_2_n0_lo rev_w7_2_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w7_3 := movingWindow (reuseWindow win7) (47, 10, 5, 10) (47, 10, 5, 10)

private theorem guards_w7_3_ok : reverseGuardsBool moving_w7_3 = true := by decide +kernel

private def data_w7_3_n0 : FastRevData :=
  { B := 273286278063011095, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 26311, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 27, u9t := 8, u9u := 3, u9w := 8, u9a := 205, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 60035, b00 := 77814353250816, b01 := 0, b02 := 88004328081280, b03 := 330711001315968, b04 := 0, c10 := 581123144893353, c11 := 37841348549059, c12 := 579946785727868, c13 := 2685386164383757, c14 := 100862350, m00 := 0, m01 := 340913029439, m02 := 1754026387215, m03 := 10262386122322, m04 := 204569, m10 := 340913029439, m11 := -57304004130908, m12 := 0, m13 := 56963091101470, m14 := 38, m20 := 1754026387215, m21 := 0, m22 := -136204980834795, m23 := 67225477223791, m24 := 162102, m30 := 10262386122322, m31 := 56963091101470, m32 := 67225477223791, m33 := -67225477223790, m34 := 1254746, m40 := 204569, m41 := 38, m42 := 162102, m43 := 1254746, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7542837996361280, EB2 := 538795711397854, p0 := ⟨0, 81, 0, 58, 281103945051472, 47, 102313843709518, 46, 0, 42, 0, 37, 0, 29, 0, 27⟩, p1 := ⟨3409153765470, 25, 2727279101666, 18, 60728319789375, 15, 7873039535146, 15, 5546678639313, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 833258862415335, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 0, 18, 1095554700863193, 15, 162055677105069, 15, 269040126152944, 14, 0, 11, 0, 9, 0, 8⟩ }

private def tight_w7_3_n0 : FastRevData :=
  { B := 273286278063011095, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 26311, u1d := 81, u1t := 25, u1u := 11, u1w := 25, u9d := 27, u9t := 8, u9u := 3, u9w := 8, u9a := 205, q1d := 162, q1t := 51, q1u := 23, q1w := 51, A1 := 60035, b00 := 77814353250816, b01 := 0, b02 := 88004328081280, b03 := 330711001315968, b04 := 0, c10 := 581123144893353, c11 := 37841348549059, c12 := 579946785727868, c13 := 2685386164383757, c14 := 100862350, m00 := 0, m01 := 340913029439, m02 := 1749174766969, m03 := 9889263925634, m04 := 196305, m10 := 340913029439, m11 := -57534003530357, m12 := 0, m13 := 57193090500919, m14 := 38, m20 := 1749174766969, m21 := 0, m22 := -135913883620073, m23 := 67082354426553, m24 := 161654, m30 := 9889263925634, m31 := 57193090500919, m32 := 67082354426553, m33 := -67082354426552, m34 := 1222794, m40 := 196305, m41 := 38, m42 := 161654, m43 := 1222794, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7542837996361280, EB2 := 538795711397854, p0 := ⟨0, 81, 0, 58, 281103945051472, 47, 102313843709518, 46, 0, 42, 0, 37, 0, 29, 0, 27⟩, p1 := ⟨3409153765470, 25, 2727279101666, 18, 60728319789375, 15, 7873039535146, 15, 5546678639313, 14, 0, 11, 0, 9, 0, 8⟩, p2 := ⟨0, 11, 0, 8, 0, 6, 833258862415335, 6, 0, 6, 0, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 0, 18, 1095554700863193, 15, 162055677105069, 15, 269040126152944, 14, 0, 11, 0, 9, 0, 8⟩ }

private theorem hdata_w7_3_n0 : mkFastRevDataN2 { moving_w7_3 with tight := false } 0 = data_w7_3_n0 := by decide +kernel

private theorem htight_w7_3_n0 : mkFastRevDataN2 { moving_w7_3 with tight := true } 0 = tight_w7_3_n0 := by decide +kernel

private theorem rev_w7_3_n0_lo :
    checkBoxFuel data_w7_3_n0 231299977927244031 23 0 data_w7_3_n0.u1d 0 data_w7_3_n0.u1t 0 (cutLevel moving_w7_3 - 1) 0 data_w7_3_n0.u1w = true := by
  decide +kernel

private theorem rev_w7_3_n0_hi :
    checkBoxFuel tight_w7_3_n0 231299977927244031 23 0 tight_w7_3_n0.u1d 0 tight_w7_3_n0.u1t (max 0 (cutLevel moving_w7_3)) tight_w7_3_n0.u1u 0 tight_w7_3_n0.u1w = true := by
  decide +kernel

private theorem rev_w7_3_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w7_3) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w7_3.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w7_3 Xstar) n2 Xstar ≤ 231299977927244031 := by
  have hmax : maxN2 moving_w7_3 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w7_3) (n2 := 0) hdata_w7_3_n0 htight_w7_3_n0 rev_w7_3_n0_lo rev_w7_3_n0_hi hch hlb hle
  | _ + 1 => omega

theorem price_w7 : AdaptiveCover win7 274454637009550341 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (63, 19, 9, 19) at h₀
  change leCap4 (addCap4 s₁ m₁) (162, 52, 25, 52) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h_0 : s₁.1 ≤ 71
  · left
    refine ⟨(63, 19, 9, 19), (162, 52, 25, 52), (63, 19, 9, 19), (71, 52, 25, 52),
      300639098321774959, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w7_0_ok, fun hn2 hch hlb hle => rev_w7_0_ok hn2 hch hlb hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (63, 19, 9, 19)
      simp only [leCap4]; omega
    · change leCap4 m₁ (162, 52, 25, 52)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · by_cases h_2 : s₁.2.2.2 ≤ 28
    · left
      refine ⟨(63, 19, 9, 19), (162, 52, 25, 52), (63, 19, 9, 19), (162, 28, 14, 28),
        300639098321774959, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w7_0_ok, fun hn2 hch hlb hle => rev_w7_0_ok hn2 hch hlb hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (63, 19, 9, 19)
        simp only [leCap4]; omega
      · change leCap4 m₁ (162, 52, 25, 52)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · by_cases h_4 : s₁.1 ≤ 99
      · left
        refine ⟨(63, 19, 9, 19), (90, 23, 11, 23), (63, 19, 9, 19), (99, 52, 25, 52),
          257699616786390878, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
          by decide +kernel, guards_w7_1_ok, fun hn2 hch hlb hle => rev_w7_1_ok hn2 hch hlb hle⟩
        · simp only [leCap4]; omega
        · simp only [leCap4]; omega
        · change leCap4 m₀ (63, 19, 9, 19)
          simp only [leCap4]; omega
        · change leCap4 m₁ (90, 23, 11, 23)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      · by_cases h_6 : s₁.2.2.2 ≤ 37
        · left
          refine ⟨(63, 19, 9, 19), (90, 23, 11, 23), (63, 19, 9, 19), (162, 37, 18, 37),
            257699616786390878, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
            by decide +kernel, guards_w7_1_ok, fun hn2 hch hlb hle => rev_w7_1_ok hn2 hch hlb hle⟩
          · simp only [leCap4]; omega
          · simp only [leCap4]; omega
          · change leCap4 m₀ (63, 19, 9, 19)
            simp only [leCap4]; omega
          · change leCap4 m₁ (90, 23, 11, 23)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        · by_cases h_8 : s₁.1 ≤ 114
          · right
            refine ⟨(62, 14, 7, 14), (62, 14, 7, 14), (0, 0, 0, 0), (114, 52, 25, 52),
              251274314818341946, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
              by decide +kernel, guards_w7_2_ok, fun hn2 hch hlb hle => rev_w7_2_ok hn2 hch hlb hle⟩
            · exact Koala7014.Bezout4Cap.leCap4_refl _
            · simp only [leCap4]; omega
            · change leCap4 m₁ (62, 14, 7, 14)
              simp only [leCap4]; omega
            · change leCap4 m₁ (62, 14, 7, 14)
              simp only [leCap4]; omega
            · unfold Chamber4; decide
            · unfold Chamber4; decide
          · by_cases h_10 : s₁.2.2.2 ≤ 41
            · right
              refine ⟨(62, 14, 7, 14), (62, 14, 7, 14), (0, 0, 0, 0), (162, 41, 20, 41),
                251274314818341946, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w7_2_ok, fun hn2 hch hlb hle => rev_w7_2_ok hn2 hch hlb hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (62, 14, 7, 14)
                simp only [leCap4]; omega
              · change leCap4 m₁ (62, 14, 7, 14)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            · right
              refine ⟨(47, 10, 5, 10), (47, 10, 5, 10), (0, 0, 0, 0), (162, 52, 25, 52),
                231299977927244031, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w7_3_ok, fun hn2 hch hlb hle => rev_w7_3_ok hn2 hch hlb hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (47, 10, 5, 10)
                simp only [leCap4]; omega
              · change leCap4 m₁ (47, 10, 5, 10)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
