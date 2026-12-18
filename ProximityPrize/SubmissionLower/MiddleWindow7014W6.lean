import ProximityPrize.SubmissionLower.ReverseCheck7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win6)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.18 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w6_0 := movingWindow win6 (75, 23, 11, 23) (169, 54, 25, 54)

private def data_w6_0 : FastRevData :=
  { B := 352762845495587020, u0d := 143, u0t := 45, u0u := 21, u0w := 45, u0a := 14793, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 26, u9t := 7, u9u := 3, u9w := 8, u9a := 65, q1d := 155, q1t := 48, q1u := 23, q1w := 48, A1 := 40509, b00 := 71184296784384, b01 := 0, b02 := 51057784300704, b03 := 321812341712736, b04 := 0, c10 := 630863172002709, c11 := 19378777164100, c12 := 327038152318551, c13 := 2930013260492805, c14 := 998010142, m00 := 0, m01 := 181110046889, m02 := 1413035911730, m03 := 12282655904136, m04 := 2532287, m10 := 181110046889, m11 := -58128269729767, m12 := 0, m13 := 57947159682879, m14 := 53, m20 := 1413035911730, m21 := 0, m22 := -141872667085757, m23 := 70229815587015, m24 := 1426370, m30 := 12282655904136, m31 := 57947159682879, m32 := 70229815587015, m33 := -70229815587014, m34 := 11931182, m40 := 2532287, m41 := 53, m42 := 1426370, m43 := 11931182, m44 := 0, e0 := 0, e1 := 0, e2 := 11246092477300, e3 := 0, e4 := 0, EB := 5718468500274175, p0 := ⟨0, 77, 23208736506396, 54, 227086724702304, 43, 188240955350135, 41, 174459365566591, 41, 130159949969850, 37, 0, 35, 0, 26⟩, p1 := ⟨724439154268, 24, 1267769371361, 17, 3259980734928, 14, 5252191339376, 14, 60066578922871, 13, 96843508350929, 12, 5871410349152, 11, 0, 7⟩, p2 := ⟨300205386320709, 11, 0, 7, 0, 7, 412728104089747, 7, 164709544327302, 6, 0, 5, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 9540444528999, 17, 876280353768510, 14, 630161868139221, 14, 540625466708034, 13, 619997115218611, 12, 0, 12, 0, 8⟩ }

private def tight_w6_0 : FastRevData :=
  { B := 352762845495587020, u0d := 143, u0t := 45, u0u := 21, u0w := 45, u0a := 14793, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 26, u9t := 7, u9u := 3, u9w := 8, u9a := 65, q1d := 155, q1t := 48, q1u := 23, q1w := 48, A1 := 40509, b00 := 71184296784384, b01 := 0, b02 := 51057784300704, b03 := 321812341712736, b04 := 0, c10 := 630863172002709, c11 := 19378777164100, c12 := 327038152318551, c13 := 2930013260492805, c14 := 998010142, m00 := 0, m01 := 181110046889, m02 := 1410407469630, m03 := 11945826674151, m04 := 2436394, m10 := 181110046889, m11 := -58329296117943, m12 := 0, m13 := 58148186071055, m14 := 53, m20 := 1410407469630, m21 := 0, m22 := -141598432960039, m23 := 70094012745205, m24 := 1422391, m30 := 11945826674151, m31 := 58148186071055, m32 := 70094012745205, m33 := -70094012745204, m34 := 11699521, m40 := 2436394, m41 := 53, m42 := 1422391, m43 := 11699521, m44 := 0, e0 := 0, e1 := 0, e2 := 11246092477300, e3 := 0, e4 := 0, EB := 5718468500274175, p0 := ⟨0, 77, 23208736506396, 54, 227086724702304, 43, 188240955350135, 41, 174459365566591, 41, 130159949969850, 37, 0, 35, 0, 26⟩, p1 := ⟨724439154268, 24, 1267769371361, 17, 3259980734928, 14, 5252191339376, 14, 60066578922871, 13, 96843508350929, 12, 5871410349152, 11, 0, 7⟩, p2 := ⟨300205386320709, 11, 0, 7, 0, 7, 412728104089747, 7, 164709544327302, 6, 0, 5, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 9540444528999, 17, 876280353768510, 14, 630161868139221, 14, 540625466708034, 13, 619997115218611, 12, 0, 12, 0, 8⟩ }

private theorem hdata_w6_0 : mkFastRevData { moving_w6_0 with tight := false } = data_w6_0 := by decide +kernel

private theorem htight_w6_0 : mkFastRevData { moving_w6_0 with tight := true } = tight_w6_0 := by decide +kernel

private theorem guards_w6_0_ok : reverseGuardsBool moving_w6_0 = true := by decide +kernel

private theorem rev_w6_0_lo :
    checkBoxFuel data_w6_0 277400326694711067 23 0 data_w6_0.u1d 0 data_w6_0.u1t 0 (cutLevel moving_w6_0 - 1) 0 data_w6_0.u1w = true := by
  decide +kernel

private theorem rev_w6_0_hi :
    checkBoxFuel tight_w6_0 277400326694711067 23 0 tight_w6_0.u1d 0 tight_w6_0.u1t (cutLevel moving_w6_0) tight_w6_0.u1u 0 tight_w6_0.u1w = true := by
  decide +kernel

private theorem rev_w6_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w6_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w6_0 Xstar) Xstar ≤ 277400326694711067 :=
  reverse_check_cut (W := moving_w6_0) hdata_w6_0 htight_w6_0 rev_w6_0_lo rev_w6_0_hi hch hle

private def moving_w6_1 := movingWindow win6 (52, 23, 11, 23) (169, 54, 25, 54)

private def data_w6_1 : FastRevData :=
  { B := 339243062407179826, u0d := 143, u0t := 45, u0u := 21, u0w := 45, u0a := 14793, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 26, u9t := 7, u9u := 3, u9w := 8, u9a := 65, q1d := 155, q1t := 48, q1u := 23, q1w := 48, A1 := 40509, b00 := 71184296784384, b01 := 0, b02 := 51057784300704, b03 := 321812341712736, b04 := 0, c10 := 628684828109254, c11 := 19378776232393, c12 := 310383383640082, c13 := 2741166164226477, c14 := 872984776, m00 := 0, m01 := 181110046889, m02 := 1408249487984, m03 := 12239578090427, m04 := 2519423, m10 := 181110046889, m11 := -50165297780256, m12 := 0, m13 := 49984187733368, m14 := 30, m20 := 1408249487984, m21 := 0, m22 := -125855781135571, m23 := 62223765823794, m24 := 1158251, m30 := 12239578090427, m31 := 49984187733368, m32 := 62223765823794, m33 := -62223765823793, m34 := 9496522, m40 := 2519423, m41 := 30, m42 := 1158251, m43 := 9496522, m44 := 0, e0 := 0, e1 := 0, e2 := 2279398835312, e3 := 0, e4 := 0, EB := 5531695102845286, p0 := ⟨0, 77, 23325998652427, 54, 226223659209566, 43, 187461155597019, 41, 173735655650229, 41, 129594990929723, 37, 0, 35, 0, 26⟩, p1 := ⟨724439602676, 24, 1267769786603, 17, 3259980782262, 14, 5252191348231, 14, 52076391853683, 13, 88621082366910, 12, 6011312716768, 11, 0, 7⟩, p2 := ⟨268622511868821, 11, 0, 7, 0, 7, 387385405046394, 7, 155935509994069, 6, 0, 5, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 0, 17, 792219377810802, 14, 618013995342368, 14, 513874795708666, 13, 593042496596684, 12, 0, 12, 0, 8⟩ }

private def tight_w6_1 : FastRevData :=
  { B := 339243062407179826, u0d := 143, u0t := 45, u0u := 21, u0w := 45, u0a := 14793, u1d := 77, u1t := 24, u1u := 11, u1w := 24, u9d := 26, u9t := 7, u9u := 3, u9w := 8, u9a := 65, q1d := 155, q1t := 48, q1u := 23, q1w := 48, A1 := 40509, b00 := 71184296784384, b01 := 0, b02 := 51057784300704, b03 := 321812341712736, b04 := 0, c10 := 628684828109254, c11 := 19378776232393, c12 := 310383383640082, c13 := 2741166164226477, c14 := 872984776, m00 := 0, m01 := 181110046889, m02 := 1405651728088, m03 := 11904610247454, m04 := 2424063, m10 := 181110046889, m11 := -50376006108201, m12 := 0, m13 := 50194896061313, m14 := 30, m20 := 1405651728088, m21 := 0, m22 := -125604664345621, m23 := 62099506308767, m24 := 1155042, m30 := 11904610247454, m31 := 50194896061313, m32 := 62099506308767, m33 := -62099506308766, m34 := 9342624, m40 := 2424063, m41 := 30, m42 := 1155042, m43 := 9342624, m44 := 0, e0 := 0, e1 := 0, e2 := 2279398835312, e3 := 0, e4 := 0, EB := 5531695102845286, p0 := ⟨0, 77, 23325998652427, 54, 226223659209566, 43, 187461155597019, 41, 173735655650229, 41, 129594990929723, 37, 0, 35, 0, 26⟩, p1 := ⟨724439602676, 24, 1267769786603, 17, 3259980782262, 14, 5252191348231, 14, 52076391853683, 13, 88621082366910, 12, 6011312716768, 11, 0, 7⟩, p2 := ⟨268622511868821, 11, 0, 7, 0, 7, 387385405046394, 7, 155935509994069, 6, 0, 5, 0, 5, 0, 3⟩, p3 := ⟨0, 24, 0, 17, 792219377810802, 14, 618013995342368, 14, 513874795708666, 13, 593042496596684, 12, 0, 12, 0, 8⟩ }

private theorem hdata_w6_1 : mkFastRevData { moving_w6_1 with tight := false } = data_w6_1 := by decide +kernel

private theorem htight_w6_1 : mkFastRevData { moving_w6_1 with tight := true } = tight_w6_1 := by decide +kernel

private theorem guards_w6_1_ok : reverseGuardsBool moving_w6_1 = true := by decide +kernel

private theorem rev_w6_1_lo :
    checkBoxFuel data_w6_1 273205533069036532 23 0 data_w6_1.u1d 0 data_w6_1.u1t 0 (cutLevel moving_w6_1 - 1) 0 data_w6_1.u1w = true := by
  decide +kernel

private theorem rev_w6_1_hi :
    checkBoxFuel tight_w6_1 273205533069036532 23 0 tight_w6_1.u1d 0 tight_w6_1.u1t (cutLevel moving_w6_1) tight_w6_1.u1u 0 tight_w6_1.u1w = true := by
  decide +kernel

private theorem rev_w6_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w6_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w6_1 Xstar) Xstar ≤ 273205533069036532 :=
  reverse_check_cut (W := moving_w6_1) hdata_w6_1 htight_w6_1 rev_w6_1_lo rev_w6_1_hi hch hle

theorem price_w6 : PriceCover win6 274491936719154755 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (75, 23, 11, 23) at h₀
  change leCap4 (addCap4 s₁ m₁) (169, 54, 25, 54) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases hd : s₀.1 ≤ 22
  · refine ⟨(75, 23, 11, 23), (169, 54, 25, 54), (23, 23, 11, 23), (169, 54, 25, 54),
        277400326694711067, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w6_0_ok, fun hch hle => rev_w6_0_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (75, 23, 11, 23)
      simp only [leCap4]; omega
    · change leCap4 m₁ (169, 54, 25, 54)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · refine ⟨(52, 23, 11, 23), (169, 54, 25, 54), (75, 23, 11, 23), (169, 54, 25, 54),
        273205533069036532, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w6_1_ok, fun hch hle => rev_w6_1_ok hch hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (52, 23, 11, 23)
      simp only [leCap4]; omega
    · change leCap4 m₁ (169, 54, 25, 54)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts
