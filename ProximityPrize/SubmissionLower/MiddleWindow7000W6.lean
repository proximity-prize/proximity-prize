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

private theorem box_6_0 : boxCertOK win6 (50, 15, 6) (144, 46, 20) (50, 15, 6) (144, 11, 11) 70 1 139 13 false = true := by decide +kernel
private theorem box_6_1 : boxCertOK win6 (50, 15, 6) (132, 34, 20) (50, 15, 6) (144, 23, 12) 70 1 139 13 false = true := by decide +kernel
private theorem box_6_2 : boxCertOK win6 (50, 15, 6) (120, 22, 20) (50, 15, 6) (144, 33, 6) 70 1 139 13 false = true := by decide +kernel
private theorem box_6_3 : boxCertOK win6 (50, 15, 6) (120, 22, 13) (50, 15, 6) (144, 33, 12) 70 1 139 13 false = true := by decide +kernel
private theorem box_6_4 : boxCertOK win6 (50, 15, 6) (131, 33, 7) (50, 15, 6) (61, 33, 20) 70 1 139 13 false = true := by decide +kernel
private theorem box_6_5 : boxCertOK win6 (50, 15, 6) (82, 33, 7) (50, 15, 6) (111, 33, 20) 70 1 139 13 false = true := by decide +kernel
private theorem box_6_6 : boxCertOK win6 (50, 15, 6) (32, 32, 7) (50, 15, 6) (124, 30, 20) 70 1 139 13 false = true := by decide +kernel
private theorem box_6_7 : boxCertOK win6 (32, 15, 7) (32, 15, 7) (124, 33, 20) (124, 33, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_8 : boxCertOK win6 (19, 19, 7) (19, 19, 7) (134, 33, 20) (134, 33, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_9 : boxCertOK win6 (9, 9, 7) (9, 9, 7) (144, 33, 20) (144, 33, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_10 : boxCertOK win6 (50, 15, 6) (110, 12, 12) (50, 15, 6) (87, 46, 20) 70 1 139 13 false = true := by decide +kernel
private theorem box_6_11 : boxCertOK win6 (50, 15, 6) (56, 12, 12) (50, 15, 6) (121, 39, 14) 70 1 139 13 false = true := by decide +kernel
private theorem box_6_12 : boxCertOK win6 (50, 15, 6) (56, 12, 5) (50, 15, 6) (104, 39, 17) 70 1 139 13 false = true := by decide +kernel
private theorem box_6_13 : boxCertOK win6 (39, 12, 5) (39, 12, 5) (121, 39, 17) (121, 39, 17) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_14 : boxCertOK win6 (22, 12, 12) (22, 12, 12) (122, 36, 17) (122, 36, 17) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_15 : boxCertOK win6 (22, 9, 9) (22, 9, 9) (122, 39, 17) (122, 39, 17) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_16 : boxCertOK win6 (56, 6, 6) (56, 6, 6) (104, 40, 17) (104, 40, 17) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_17 : boxCertOK win6 (39, 6, 6) (39, 6, 6) (122, 40, 17) (122, 40, 17) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_18 : boxCertOK win6 (56, 12, 2) (56, 12, 2) (104, 40, 18) (104, 40, 18) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_19 : boxCertOK win6 (39, 12, 2) (39, 12, 2) (122, 40, 18) (122, 40, 18) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_20 : boxCertOK win6 (21, 12, 12) (21, 12, 12) (126, 40, 9) (126, 40, 9) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_21 : boxCertOK win6 (21, 12, 10) (21, 12, 10) (126, 40, 18) (126, 40, 18) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_22 : boxCertOK win6 (56, 12, 1) (56, 12, 1) (106, 40, 20) (106, 40, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_23 : boxCertOK win6 (37, 12, 1) (37, 12, 1) (126, 40, 20) (126, 40, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_24 : boxCertOK win6 (56, 5, 5) (56, 5, 5) (106, 46, 20) (106, 46, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_25 : boxCertOK win6 (37, 5, 5) (37, 5, 5) (126, 46, 20) (126, 46, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_26 : boxCertOK win6 (17, 12, 12) (17, 12, 12) (144, 46, 11) (144, 46, 11) 139 13 139 13 true = true := by decide +kernel
private theorem box_6_27 : boxCertOK win6 (17, 12, 8) (17, 12, 8) (144, 46, 20) (144, 46, 20) 139 13 139 13 true = true := by decide +kernel

theorem cover_win6 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (144, 46, 20)) : CoverAt win6 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 144 ∧ S.2.1 + H.2.1 ≤ 46 ∧ S.2.2 + H.2.2 ≤ 20 := hc
  by_cases hsplit0 : S.2.1 ≤ 33
  · by_cases hsplit0 : S.2.2 ≤ 12
    · by_cases hsplit0 : S.2.1 ≤ 23
      · by_cases hsplit0 : S.2.1 ≤ 11
        · exact ⟨(144, 11, 11), (144, 46, 20),
            ⟨by change S.1 ≤ 144; omega, by change S.2.1 ≤ 11; omega, by change S.2.2 ≤ 11; omega⟩,
            ⟨by change H.1 ≤ 144; omega, by change H.2.1 ≤ 46; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_6_0⟩
        · exact ⟨(144, 23, 12), (132, 34, 20),
            ⟨by change S.1 ≤ 144; omega, by change S.2.1 ≤ 23; omega, by change S.2.2 ≤ 12; omega⟩,
            ⟨by change H.1 ≤ 132; omega, by change H.2.1 ≤ 34; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_6_1⟩
      · by_cases hsplit2 : S.2.2 ≤ 6
        · exact ⟨(144, 33, 6), (120, 22, 20),
            ⟨by change S.1 ≤ 144; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 6; omega⟩,
            ⟨by change H.1 ≤ 120; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_6_2⟩
        · exact ⟨(144, 33, 12), (120, 22, 13),
            ⟨by change S.1 ≤ 144; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 12; omega⟩,
            ⟨by change H.1 ≤ 120; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 13; omega⟩, Or.inl box_6_3⟩
    · by_cases hsplit4 : S.1 ≤ 124
      · by_cases hsplit4 : S.1 ≤ 111
        · by_cases hsplit4 : S.1 ≤ 61
          · exact ⟨(61, 33, 20), (131, 33, 7),
              ⟨by change S.1 ≤ 61; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 131; omega, by change H.2.1 ≤ 33; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_6_4⟩
          · exact ⟨(111, 33, 20), (82, 33, 7),
              ⟨by change S.1 ≤ 111; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 82; omega, by change H.2.1 ≤ 33; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_6_5⟩
        · by_cases hsplit6 : S.2.1 ≤ 30
          · exact ⟨(124, 30, 20), (32, 32, 7),
              ⟨by change S.1 ≤ 124; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 32; omega, by change H.2.1 ≤ 32; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_6_6⟩
          · exact ⟨(124, 33, 20), (32, 15, 7),
              ⟨by change S.1 ≤ 124; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 32; omega, by change H.2.1 ≤ 15; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_6_7⟩
      · by_cases hsplit8 : S.1 ≤ 134
        · exact ⟨(134, 33, 20), (19, 19, 7),
            ⟨by change S.1 ≤ 134; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_6_8⟩
        · exact ⟨(144, 33, 20), (9, 9, 7),
            ⟨by change S.1 ≤ 144; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 9; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_6_9⟩
  · by_cases hsplit10 : S.1 ≤ 126
    · by_cases hsplit10 : S.1 ≤ 87
      · exact ⟨(87, 46, 20), (110, 12, 12),
          ⟨by change S.1 ≤ 87; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
          ⟨by change H.1 ≤ 110; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inl box_6_10⟩
      · by_cases hsplit11 : S.2.1 ≤ 40
        · by_cases hsplit11 : S.2.2 ≤ 18
          · by_cases hsplit11 : S.1 ≤ 122
            · by_cases hsplit11 : S.2.2 ≤ 17
              · by_cases hsplit11 : S.2.1 ≤ 39
                · by_cases hsplit11 : S.1 ≤ 121
                  · by_cases hsplit11 : S.2.2 ≤ 14
                    · exact ⟨(121, 39, 14), (56, 12, 12),
                        ⟨by change S.1 ≤ 121; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 14; omega⟩,
                        ⟨by change H.1 ≤ 56; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inl box_6_11⟩
                    · by_cases hsplit12 : S.1 ≤ 104
                      · exact ⟨(104, 39, 17), (56, 12, 5),
                          ⟨by change S.1 ≤ 104; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 17; omega⟩,
                          ⟨by change H.1 ≤ 56; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_6_12⟩
                      · exact ⟨(121, 39, 17), (39, 12, 5),
                          ⟨by change S.1 ≤ 121; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 17; omega⟩,
                          ⟨by change H.1 ≤ 39; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_6_13⟩
                  · by_cases hsplit14 : S.2.1 ≤ 36
                    · exact ⟨(122, 36, 17), (22, 12, 12),
                        ⟨by change S.1 ≤ 122; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 17; omega⟩,
                        ⟨by change H.1 ≤ 22; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inr box_6_14⟩
                    · exact ⟨(122, 39, 17), (22, 9, 9),
                        ⟨by change S.1 ≤ 122; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 17; omega⟩,
                        ⟨by change H.1 ≤ 22; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_6_15⟩
                · by_cases hsplit16 : S.1 ≤ 104
                  · exact ⟨(104, 40, 17), (56, 6, 6),
                      ⟨by change S.1 ≤ 104; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
                      ⟨by change H.1 ≤ 56; omega, by change H.2.1 ≤ 6; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_6_16⟩
                  · exact ⟨(122, 40, 17), (39, 6, 6),
                      ⟨by change S.1 ≤ 122; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
                      ⟨by change H.1 ≤ 39; omega, by change H.2.1 ≤ 6; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_6_17⟩
              · by_cases hsplit18 : S.1 ≤ 104
                · exact ⟨(104, 40, 18), (56, 12, 2),
                    ⟨by change S.1 ≤ 104; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 18; omega⟩,
                    ⟨by change H.1 ≤ 56; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_6_18⟩
                · exact ⟨(122, 40, 18), (39, 12, 2),
                    ⟨by change S.1 ≤ 122; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 18; omega⟩,
                    ⟨by change H.1 ≤ 39; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_6_19⟩
            · by_cases hsplit20 : S.2.2 ≤ 9
              · exact ⟨(126, 40, 9), (21, 12, 12),
                  ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 9; omega⟩,
                  ⟨by change H.1 ≤ 21; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inr box_6_20⟩
              · exact ⟨(126, 40, 18), (21, 12, 10),
                  ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 18; omega⟩,
                  ⟨by change H.1 ≤ 21; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_6_21⟩
          · by_cases hsplit22 : S.1 ≤ 106
            · exact ⟨(106, 40, 20), (56, 12, 1),
                ⟨by change S.1 ≤ 106; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 20; omega⟩,
                ⟨by change H.1 ≤ 56; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_6_22⟩
            · exact ⟨(126, 40, 20), (37, 12, 1),
                ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 20; omega⟩,
                ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_6_23⟩
        · by_cases hsplit24 : S.1 ≤ 106
          · exact ⟨(106, 46, 20), (56, 5, 5),
              ⟨by change S.1 ≤ 106; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 56; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_6_24⟩
          · exact ⟨(126, 46, 20), (37, 5, 5),
              ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_6_25⟩
    · by_cases hsplit26 : S.2.2 ≤ 11
      · exact ⟨(144, 46, 11), (17, 12, 12),
          ⟨by change S.1 ≤ 144; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 11; omega⟩,
          ⟨by change H.1 ≤ 17; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inr box_6_26⟩
      · exact ⟨(144, 46, 20), (17, 12, 8),
          ⟨by change S.1 ≤ 144; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
          ⟨by change H.1 ≤ 17; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_6_27⟩

end

end Koala7000.MiddleWindow7000
