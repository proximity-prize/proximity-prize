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

private theorem box_0_0 : boxCertOK win0 (68, 21, 9) (153, 49, 23) (68, 21, 9) (135, 30, 6) 85 1 134 14 false = true := by decide +kernel
private theorem box_0_1 : boxCertOK win0 (68, 21, 9) (146, 42, 16) (68, 21, 9) (135, 30, 13) 85 1 134 14 false = true := by decide +kernel
private theorem box_0_2 : boxCertOK win0 (68, 21, 9) (139, 35, 9) (68, 21, 9) (114, 30, 23) 85 1 134 14 false = true := by decide +kernel
private theorem box_0_3 : boxCertOK win0 (38, 35, 9) (38, 35, 9) (135, 30, 23) (135, 30, 23) 134 14 134 14 true = true := by decide +kernel
private theorem box_0_4 : boxCertOK win0 (68, 21, 9) (122, 18, 18) (68, 21, 9) (104, 41, 16) 85 1 134 14 false = true := by decide +kernel
private theorem box_0_5 : boxCertOK win0 (68, 21, 9) (122, 18, 6) (68, 21, 9) (67, 41, 23) 85 1 134 14 false = true := by decide +kernel
private theorem box_0_6 : boxCertOK win0 (85, 18, 6) (85, 18, 6) (104, 41, 23) (104, 41, 23) 134 14 134 14 true = true := by decide +kernel
private theorem box_0_7 : boxCertOK win0 (48, 18, 18) (48, 18, 18) (106, 41, 11) (106, 41, 11) 134 14 134 14 true = true := by decide +kernel
private theorem box_0_8 : boxCertOK win0 (48, 18, 11) (48, 18, 11) (106, 41, 23) (106, 41, 23) 134 14 134 14 true = true := by decide +kernel
private theorem box_0_9 : boxCertOK win0 (46, 18, 18) (46, 18, 18) (112, 41, 11) (112, 41, 11) 134 14 134 14 true = true := by decide +kernel
private theorem box_0_10 : boxCertOK win0 (46, 18, 11) (46, 18, 11) (112, 41, 23) (112, 41, 23) 134 14 134 14 true = true := by decide +kernel
private theorem box_0_11 : boxCertOK win0 (40, 18, 18) (40, 18, 18) (135, 41, 11) (135, 41, 11) 134 14 134 14 true = true := by decide +kernel
private theorem box_0_12 : boxCertOK win0 (40, 18, 11) (40, 18, 11) (135, 41, 23) (135, 41, 23) 134 14 134 14 true = true := by decide +kernel
private theorem box_0_13 : boxCertOK win0 (111, 7, 7) (111, 7, 7) (84, 49, 23) (84, 49, 23) 134 14 134 14 true = true := by decide +kernel
private theorem box_0_14 : boxCertOK win0 (68, 7, 7) (68, 7, 7) (135, 49, 23) (135, 49, 23) 134 14 134 14 true = true := by decide +kernel
private theorem box_0_15 : boxCertOK win0 (17, 17, 17) (17, 17, 17) (153, 49, 23) (153, 49, 23) 134 14 134 14 true = true := by decide +kernel

theorem cover_win0 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (153, 49, 23)) : CoverAt win0 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 153 ∧ S.2.1 + H.2.1 ≤ 49 ∧ S.2.2 + H.2.2 ≤ 23 := hc
  by_cases hsplit0 : S.1 ≤ 135
  · by_cases hsplit0 : S.2.1 ≤ 41
    · by_cases hsplit0 : S.2.1 ≤ 30
      · by_cases hsplit0 : S.2.2 ≤ 13
        · by_cases hsplit0 : S.2.2 ≤ 6
          · exact ⟨(135, 30, 6), (153, 49, 23),
              ⟨by change S.1 ≤ 135; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 6; omega⟩,
              ⟨by change H.1 ≤ 153; omega, by change H.2.1 ≤ 49; omega, by change H.2.2 ≤ 23; omega⟩, Or.inl box_0_0⟩
          · exact ⟨(135, 30, 13), (146, 42, 16),
              ⟨by change S.1 ≤ 135; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 13; omega⟩,
              ⟨by change H.1 ≤ 146; omega, by change H.2.1 ≤ 42; omega, by change H.2.2 ≤ 16; omega⟩, Or.inl box_0_1⟩
        · by_cases hsplit2 : S.1 ≤ 114
          · exact ⟨(114, 30, 23), (139, 35, 9),
              ⟨by change S.1 ≤ 114; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 23; omega⟩,
              ⟨by change H.1 ≤ 139; omega, by change H.2.1 ≤ 35; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_0_2⟩
          · exact ⟨(135, 30, 23), (38, 35, 9),
              ⟨by change S.1 ≤ 135; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 23; omega⟩,
              ⟨by change H.1 ≤ 38; omega, by change H.2.1 ≤ 35; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_0_3⟩
      · by_cases hsplit4 : S.1 ≤ 112
        · by_cases hsplit4 : S.1 ≤ 106
          · by_cases hsplit4 : S.1 ≤ 104
            · by_cases hsplit4 : S.2.2 ≤ 16
              · exact ⟨(104, 41, 16), (122, 18, 18),
                  ⟨by change S.1 ≤ 104; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 16; omega⟩,
                  ⟨by change H.1 ≤ 122; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 18; omega⟩, Or.inl box_0_4⟩
              · by_cases hsplit5 : S.1 ≤ 67
                · exact ⟨(67, 41, 23), (122, 18, 6),
                    ⟨by change S.1 ≤ 67; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 23; omega⟩,
                    ⟨by change H.1 ≤ 122; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 6; omega⟩, Or.inl box_0_5⟩
                · exact ⟨(104, 41, 23), (85, 18, 6),
                    ⟨by change S.1 ≤ 104; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 23; omega⟩,
                    ⟨by change H.1 ≤ 85; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_0_6⟩
            · by_cases hsplit7 : S.2.2 ≤ 11
              · exact ⟨(106, 41, 11), (48, 18, 18),
                  ⟨by change S.1 ≤ 106; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 11; omega⟩,
                  ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 18; omega⟩, Or.inr box_0_7⟩
              · exact ⟨(106, 41, 23), (48, 18, 11),
                  ⟨by change S.1 ≤ 106; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 23; omega⟩,
                  ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_0_8⟩
          · by_cases hsplit9 : S.2.2 ≤ 11
            · exact ⟨(112, 41, 11), (46, 18, 18),
                ⟨by change S.1 ≤ 112; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 11; omega⟩,
                ⟨by change H.1 ≤ 46; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 18; omega⟩, Or.inr box_0_9⟩
            · exact ⟨(112, 41, 23), (46, 18, 11),
                ⟨by change S.1 ≤ 112; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 23; omega⟩,
                ⟨by change H.1 ≤ 46; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_0_10⟩
        · by_cases hsplit11 : S.2.2 ≤ 11
          · exact ⟨(135, 41, 11), (40, 18, 18),
              ⟨by change S.1 ≤ 135; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 11; omega⟩,
              ⟨by change H.1 ≤ 40; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 18; omega⟩, Or.inr box_0_11⟩
          · exact ⟨(135, 41, 23), (40, 18, 11),
              ⟨by change S.1 ≤ 135; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 23; omega⟩,
              ⟨by change H.1 ≤ 40; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_0_12⟩
    · by_cases hsplit13 : S.1 ≤ 84
      · exact ⟨(84, 49, 23), (111, 7, 7),
          ⟨by change S.1 ≤ 84; omega, by change S.2.1 ≤ 49; omega, by change S.2.2 ≤ 23; omega⟩,
          ⟨by change H.1 ≤ 111; omega, by change H.2.1 ≤ 7; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_0_13⟩
      · exact ⟨(135, 49, 23), (68, 7, 7),
          ⟨by change S.1 ≤ 135; omega, by change S.2.1 ≤ 49; omega, by change S.2.2 ≤ 23; omega⟩,
          ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 7; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_0_14⟩
  · exact ⟨(153, 49, 23), (17, 17, 17),
      ⟨by change S.1 ≤ 153; omega, by change S.2.1 ≤ 49; omega, by change S.2.2 ≤ 23; omega⟩,
      ⟨by change H.1 ≤ 17; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 17; omega⟩, Or.inr box_0_15⟩

end

end Koala7000.MiddleWindow7000
