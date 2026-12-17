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

private theorem box_4_0 : boxCertOK win4 (57, 17, 7) (141, 45, 20) (57, 17, 7) (141, 14, 10) 74 1 139 13 false = true := by decide +kernel
private theorem box_4_1 : boxCertOK win4 (57, 17, 7) (126, 30, 20) (57, 17, 7) (141, 30, 10) 74 1 139 13 false = true := by decide +kernel
private theorem box_4_2 : boxCertOK win4 (57, 17, 7) (130, 34, 9) (57, 17, 7) (107, 30, 20) 74 1 139 13 false = true := by decide +kernel
private theorem box_4_3 : boxCertOK win4 (57, 17, 7) (33, 33, 9) (57, 17, 7) (118, 30, 17) 74 1 139 13 false = true := by decide +kernel
private theorem box_4_4 : boxCertOK win4 (33, 27, 2) (33, 27, 2) (118, 30, 20) (118, 30, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_4_5 : boxCertOK win4 (22, 22, 9) (22, 22, 9) (141, 30, 15) (141, 30, 15) 139 13 139 13 true = true := by decide +kernel
private theorem box_4_6 : boxCertOK win4 (22, 22, 4) (22, 22, 4) (141, 30, 20) (141, 30, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_4_7 : boxCertOK win4 (57, 17, 7) (110, 14, 14) (57, 17, 7) (83, 43, 20) 74 1 139 13 false = true := by decide +kernel
private theorem box_4_8 : boxCertOK win4 (57, 17, 7) (57, 14, 14) (57, 17, 7) (116, 36, 13) 74 1 139 13 false = true := by decide +kernel
private theorem box_4_9 : boxCertOK win4 (57, 14, 6) (57, 14, 6) (116, 36, 15) (116, 36, 15) 139 13 139 13 true = true := by decide +kernel
private theorem box_4_10 : boxCertOK win4 (57, 8, 8) (57, 8, 8) (116, 43, 15) (116, 43, 15) 139 13 139 13 true = true := by decide +kernel
private theorem box_4_11 : boxCertOK win4 (57, 14, 4) (57, 14, 4) (99, 43, 20) (99, 43, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_4_12 : boxCertOK win4 (41, 14, 4) (41, 14, 4) (116, 43, 20) (116, 43, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_4_13 : boxCertOK win4 (97, 1, 1) (97, 1, 1) (79, 45, 20) (79, 45, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_4_14 : boxCertOK win4 (61, 1, 1) (61, 1, 1) (116, 45, 20) (116, 45, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_4_15 : boxCertOK win4 (24, 14, 14) (24, 14, 14) (122, 45, 9) (122, 45, 9) 139 13 139 13 true = true := by decide +kernel
private theorem box_4_16 : boxCertOK win4 (24, 14, 10) (24, 14, 10) (122, 45, 20) (122, 45, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_4_17 : boxCertOK win4 (18, 14, 14) (18, 14, 14) (141, 45, 9) (141, 45, 9) 139 13 139 13 true = true := by decide +kernel
private theorem box_4_18 : boxCertOK win4 (18, 14, 10) (18, 14, 10) (141, 45, 20) (141, 45, 20) 139 13 139 13 true = true := by decide +kernel

theorem cover_win4 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (141, 45, 20)) : CoverAt win4 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 141 ∧ S.2.1 + H.2.1 ≤ 45 ∧ S.2.2 + H.2.2 ≤ 20 := hc
  by_cases hsplit0 : S.2.1 ≤ 30
  · by_cases hsplit0 : S.2.2 ≤ 10
    · by_cases hsplit0 : S.2.1 ≤ 14
      · exact ⟨(141, 14, 10), (141, 45, 20),
          ⟨by change S.1 ≤ 141; omega, by change S.2.1 ≤ 14; omega, by change S.2.2 ≤ 10; omega⟩,
          ⟨by change H.1 ≤ 141; omega, by change H.2.1 ≤ 45; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_4_0⟩
      · exact ⟨(141, 30, 10), (126, 30, 20),
          ⟨by change S.1 ≤ 141; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 10; omega⟩,
          ⟨by change H.1 ≤ 126; omega, by change H.2.1 ≤ 30; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_4_1⟩
    · by_cases hsplit2 : S.1 ≤ 118
      · by_cases hsplit2 : S.1 ≤ 107
        · exact ⟨(107, 30, 20), (130, 34, 9),
            ⟨by change S.1 ≤ 107; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 130; omega, by change H.2.1 ≤ 34; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_4_2⟩
        · by_cases hsplit3 : S.2.2 ≤ 17
          · exact ⟨(118, 30, 17), (33, 33, 9),
              ⟨by change S.1 ≤ 118; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 33; omega, by change H.2.1 ≤ 33; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_4_3⟩
          · exact ⟨(118, 30, 20), (33, 27, 2),
              ⟨by change S.1 ≤ 118; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 33; omega, by change H.2.1 ≤ 27; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_4_4⟩
      · by_cases hsplit5 : S.2.2 ≤ 15
        · exact ⟨(141, 30, 15), (22, 22, 9),
            ⟨by change S.1 ≤ 141; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 15; omega⟩,
            ⟨by change H.1 ≤ 22; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_4_5⟩
        · exact ⟨(141, 30, 20), (22, 22, 4),
            ⟨by change S.1 ≤ 141; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 22; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_4_6⟩
  · by_cases hsplit7 : S.1 ≤ 122
    · by_cases hsplit7 : S.1 ≤ 116
      · by_cases hsplit7 : S.2.1 ≤ 43
        · by_cases hsplit7 : S.1 ≤ 83
          · exact ⟨(83, 43, 20), (110, 14, 14),
              ⟨by change S.1 ≤ 83; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 110; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 14; omega⟩, Or.inl box_4_7⟩
          · by_cases hsplit8 : S.2.2 ≤ 15
            · by_cases hsplit8 : S.2.1 ≤ 36
              · by_cases hsplit8 : S.2.2 ≤ 13
                · exact ⟨(116, 36, 13), (57, 14, 14),
                    ⟨by change S.1 ≤ 116; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 13; omega⟩,
                    ⟨by change H.1 ≤ 57; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 14; omega⟩, Or.inl box_4_8⟩
                · exact ⟨(116, 36, 15), (57, 14, 6),
                    ⟨by change S.1 ≤ 116; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 15; omega⟩,
                    ⟨by change H.1 ≤ 57; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_4_9⟩
              · exact ⟨(116, 43, 15), (57, 8, 8),
                  ⟨by change S.1 ≤ 116; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 15; omega⟩,
                  ⟨by change H.1 ≤ 57; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_4_10⟩
            · by_cases hsplit11 : S.1 ≤ 99
              · exact ⟨(99, 43, 20), (57, 14, 4),
                  ⟨by change S.1 ≤ 99; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 57; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_4_11⟩
              · exact ⟨(116, 43, 20), (41, 14, 4),
                  ⟨by change S.1 ≤ 116; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 41; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_4_12⟩
        · by_cases hsplit13 : S.1 ≤ 79
          · exact ⟨(79, 45, 20), (97, 1, 1),
              ⟨by change S.1 ≤ 79; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 97; omega, by change H.2.1 ≤ 1; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_4_13⟩
          · exact ⟨(116, 45, 20), (61, 1, 1),
              ⟨by change S.1 ≤ 116; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 61; omega, by change H.2.1 ≤ 1; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_4_14⟩
      · by_cases hsplit15 : S.2.2 ≤ 9
        · exact ⟨(122, 45, 9), (24, 14, 14),
            ⟨by change S.1 ≤ 122; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 9; omega⟩,
            ⟨by change H.1 ≤ 24; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 14; omega⟩, Or.inr box_4_15⟩
        · exact ⟨(122, 45, 20), (24, 14, 10),
            ⟨by change S.1 ≤ 122; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 24; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_4_16⟩
    · by_cases hsplit17 : S.2.2 ≤ 9
      · exact ⟨(141, 45, 9), (18, 14, 14),
          ⟨by change S.1 ≤ 141; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 9; omega⟩,
          ⟨by change H.1 ≤ 18; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 14; omega⟩, Or.inr box_4_17⟩
      · exact ⟨(141, 45, 20), (18, 14, 10),
          ⟨by change S.1 ≤ 141; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
          ⟨by change H.1 ≤ 18; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_4_18⟩

end

end Koala7000.MiddleWindow7000
