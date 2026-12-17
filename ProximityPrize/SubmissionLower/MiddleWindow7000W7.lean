import ProximityPrize.SubmissionLower.MiddleWindow7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleWindow7000

open Koala7000.Protocol
open Koala7000.MiddleBanks (WindowCert MiddleBanksData middle_banks_7000 win win0 win1 win2 win3 win4 win5 win6 win7 win8 win9)
open Koala7000.Bezout3Cap
open Koala7000.StaticDiff (IsZFree zCoeff T7000 b7000 hasCap3_mono)
open Koala7000.StaticSurface
open Koala7000.FloorBeforeFrob
open Koala7000.Cascade26A
open Koala7000.IsolatedJet22J
open Koala7000.Closing
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)

noncomputable section

private theorem box_7_0 : boxCertOK win7 (46, 13, 6) (143, 45, 20) (46, 13, 6) (71, 18, 18) 77 1 149 14 false = true := by decide +kernel
private theorem box_7_1 : boxCertOK win7 (46, 13, 6) (71, 45, 20) (46, 13, 6) (143, 18, 18) 77 1 149 14 false = true := by decide +kernel
private theorem box_7_2 : boxCertOK win7 (46, 13, 6) (124, 26, 20) (46, 13, 6) (80, 25, 20) 77 1 149 14 false = true := by decide +kernel
private theorem box_7_3 : boxCertOK win7 (46, 13, 6) (62, 26, 20) (46, 13, 6) (143, 25, 20) 77 1 149 14 false = true := by decide +kernel
private theorem box_7_4 : boxCertOK win7 (46, 13, 6) (117, 19, 19) (46, 13, 6) (126, 33, 12) 77 1 149 14 false = true := by decide +kernel
private theorem box_7_5 : boxCertOK win7 (46, 13, 6) (117, 19, 7) (46, 13, 6) (110, 33, 20) 77 1 149 14 false = true := by decide +kernel
private theorem box_7_6 : boxCertOK win7 (46, 13, 6) (32, 19, 7) (46, 13, 6) (126, 33, 17) 77 1 149 14 false = true := by decide +kernel
private theorem box_7_7 : boxCertOK win7 (32, 19, 2) (32, 19, 2) (126, 33, 20) (126, 33, 20) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_8 : boxCertOK win7 (46, 13, 6) (16, 16, 16) (46, 13, 6) (143, 33, 11) 77 1 149 14 false = true := by decide +kernel
private theorem box_7_9 : boxCertOK win7 (16, 16, 8) (16, 16, 8) (143, 33, 20) (143, 33, 20) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_10 : boxCertOK win7 (46, 13, 6) (109, 11, 11) (46, 13, 6) (88, 45, 20) 77 1 149 14 false = true := by decide +kernel
private theorem box_7_11 : boxCertOK win7 (46, 13, 6) (54, 11, 11) (46, 13, 6) (113, 39, 17) 77 1 149 14 false = true := by decide +kernel
private theorem box_7_12 : boxCertOK win7 (46, 13, 6) (29, 11, 11) (46, 13, 6) (123, 39, 11) 77 1 149 14 false = true := by decide +kernel
private theorem box_7_13 : boxCertOK win7 (29, 11, 8) (29, 11, 8) (123, 39, 17) (123, 39, 17) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_14 : boxCertOK win7 (54, 11, 2) (54, 11, 2) (105, 39, 18) (105, 39, 18) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_15 : boxCertOK win7 (37, 11, 2) (37, 11, 2) (123, 39, 18) (123, 39, 18) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_16 : boxCertOK win7 (19, 12, 11) (19, 12, 11) (126, 39, 9) (126, 39, 9) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_17 : boxCertOK win7 (19, 11, 10) (19, 11, 10) (126, 39, 18) (126, 39, 18) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_18 : boxCertOK win7 (54, 6, 5) (54, 6, 5) (107, 40, 18) (107, 40, 18) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_19 : boxCertOK win7 (35, 6, 5) (35, 6, 5) (126, 40, 18) (126, 40, 18) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_20 : boxCertOK win7 (54, 11, 1) (54, 11, 1) (107, 40, 20) (107, 40, 20) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_21 : boxCertOK win7 (35, 11, 1) (35, 11, 1) (126, 40, 20) (126, 40, 20) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_22 : boxCertOK win7 (54, 5, 4) (54, 5, 4) (107, 45, 20) (107, 45, 20) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_23 : boxCertOK win7 (35, 5, 4) (35, 5, 4) (126, 45, 20) (126, 45, 20) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_24 : boxCertOK win7 (16, 12, 11) (16, 12, 11) (143, 45, 11) (143, 45, 11) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_25 : boxCertOK win7 (16, 11, 8) (16, 11, 8) (143, 39, 20) (143, 39, 20) 149 14 149 14 true = true := by decide +kernel
private theorem box_7_26 : boxCertOK win7 (16, 6, 5) (16, 6, 5) (143, 45, 20) (143, 45, 20) 149 14 149 14 true = true := by decide +kernel

theorem cover_win7 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (143, 45, 20)) : CoverAt win7 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 143 ∧ S.2.1 + H.2.1 ≤ 45 ∧ S.2.2 + H.2.2 ≤ 20 := hc
  by_cases hsplit0 : S.2.1 ≤ 33
  · by_cases hsplit0 : S.2.1 ≤ 25
    · by_cases hsplit0 : S.2.1 ≤ 18
      · by_cases hsplit0 : S.1 ≤ 71
        · exact ⟨(71, 18, 18), (143, 45, 20),
            ⟨by change S.1 ≤ 71; omega, by change S.2.1 ≤ 18; omega, by change S.2.2 ≤ 18; omega⟩,
            ⟨by change H.1 ≤ 143; omega, by change H.2.1 ≤ 45; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_7_0⟩
        · exact ⟨(143, 18, 18), (71, 45, 20),
            ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 18; omega, by change S.2.2 ≤ 18; omega⟩,
            ⟨by change H.1 ≤ 71; omega, by change H.2.1 ≤ 45; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_7_1⟩
      · by_cases hsplit2 : S.1 ≤ 80
        · exact ⟨(80, 25, 20), (124, 26, 20),
            ⟨by change S.1 ≤ 80; omega, by change S.2.1 ≤ 25; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 124; omega, by change H.2.1 ≤ 26; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_7_2⟩
        · exact ⟨(143, 25, 20), (62, 26, 20),
            ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 25; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 62; omega, by change H.2.1 ≤ 26; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_7_3⟩
    · by_cases hsplit4 : S.1 ≤ 126
      · by_cases hsplit4 : S.2.2 ≤ 12
        · exact ⟨(126, 33, 12), (117, 19, 19),
            ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 12; omega⟩,
            ⟨by change H.1 ≤ 117; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 19; omega⟩, Or.inl box_7_4⟩
        · by_cases hsplit5 : S.1 ≤ 110
          · exact ⟨(110, 33, 20), (117, 19, 7),
              ⟨by change S.1 ≤ 110; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 117; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_7_5⟩
          · by_cases hsplit6 : S.2.2 ≤ 17
            · exact ⟨(126, 33, 17), (32, 19, 7),
                ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 32; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_7_6⟩
            · exact ⟨(126, 33, 20), (32, 19, 2),
                ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
                ⟨by change H.1 ≤ 32; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_7_7⟩
      · by_cases hsplit8 : S.2.2 ≤ 11
        · exact ⟨(143, 33, 11), (16, 16, 16),
            ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 11; omega⟩,
            ⟨by change H.1 ≤ 16; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 16; omega⟩, Or.inl box_7_8⟩
        · exact ⟨(143, 33, 20), (16, 16, 8),
            ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 16; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_7_9⟩
  · by_cases hsplit10 : S.1 ≤ 126
    · by_cases hsplit10 : S.1 ≤ 88
      · exact ⟨(88, 45, 20), (109, 11, 11),
          ⟨by change S.1 ≤ 88; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
          ⟨by change H.1 ≤ 109; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_7_10⟩
      · by_cases hsplit11 : S.2.1 ≤ 40
        · by_cases hsplit11 : S.2.2 ≤ 18
          · by_cases hsplit11 : S.2.1 ≤ 39
            · by_cases hsplit11 : S.1 ≤ 123
              · by_cases hsplit11 : S.2.2 ≤ 17
                · by_cases hsplit11 : S.1 ≤ 113
                  · exact ⟨(113, 39, 17), (54, 11, 11),
                      ⟨by change S.1 ≤ 113; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 17; omega⟩,
                      ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_7_11⟩
                  · by_cases hsplit12 : S.2.2 ≤ 11
                    · exact ⟨(123, 39, 11), (29, 11, 11),
                        ⟨by change S.1 ≤ 123; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 11; omega⟩,
                        ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_7_12⟩
                    · exact ⟨(123, 39, 17), (29, 11, 8),
                        ⟨by change S.1 ≤ 123; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 17; omega⟩,
                        ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_7_13⟩
                · by_cases hsplit14 : S.1 ≤ 105
                  · exact ⟨(105, 39, 18), (54, 11, 2),
                      ⟨by change S.1 ≤ 105; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 18; omega⟩,
                      ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_7_14⟩
                  · exact ⟨(123, 39, 18), (37, 11, 2),
                      ⟨by change S.1 ≤ 123; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 18; omega⟩,
                      ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_7_15⟩
              · by_cases hsplit16 : S.2.2 ≤ 9
                · exact ⟨(126, 39, 9), (19, 12, 11),
                    ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 9; omega⟩,
                    ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_7_16⟩
                · exact ⟨(126, 39, 18), (19, 11, 10),
                    ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 18; omega⟩,
                    ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_7_17⟩
            · by_cases hsplit18 : S.1 ≤ 107
              · exact ⟨(107, 40, 18), (54, 6, 5),
                  ⟨by change S.1 ≤ 107; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 18; omega⟩,
                  ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 6; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_7_18⟩
              · exact ⟨(126, 40, 18), (35, 6, 5),
                  ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 18; omega⟩,
                  ⟨by change H.1 ≤ 35; omega, by change H.2.1 ≤ 6; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_7_19⟩
          · by_cases hsplit20 : S.1 ≤ 107
            · exact ⟨(107, 40, 20), (54, 11, 1),
                ⟨by change S.1 ≤ 107; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 20; omega⟩,
                ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_7_20⟩
            · exact ⟨(126, 40, 20), (35, 11, 1),
                ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 20; omega⟩,
                ⟨by change H.1 ≤ 35; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_7_21⟩
        · by_cases hsplit22 : S.1 ≤ 107
          · exact ⟨(107, 45, 20), (54, 5, 4),
              ⟨by change S.1 ≤ 107; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_7_22⟩
          · exact ⟨(126, 45, 20), (35, 5, 4),
              ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 35; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_7_23⟩
    · by_cases hsplit24 : S.2.2 ≤ 11
      · exact ⟨(143, 45, 11), (16, 12, 11),
          ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 11; omega⟩,
          ⟨by change H.1 ≤ 16; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_7_24⟩
      · by_cases hsplit25 : S.2.1 ≤ 39
        · exact ⟨(143, 39, 20), (16, 11, 8),
            ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 16; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_7_25⟩
        · exact ⟨(143, 45, 20), (16, 6, 5),
            ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 16; omega, by change H.2.1 ≤ 6; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_7_26⟩

end

end Koala7000.MiddleWindow7000
