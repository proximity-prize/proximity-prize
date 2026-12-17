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

private theorem box_8_0 : boxCertOK win8 (45, 12, 5) (178, 56, 25) (45, 12, 5) (178, 16, 13) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_1 : boxCertOK win8 (45, 12, 5) (161, 39, 25) (45, 12, 5) (178, 33, 13) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_2 : boxCertOK win8 (45, 12, 5) (164, 42, 11) (45, 12, 5) (95, 33, 25) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_3 : boxCertOK win8 (45, 12, 5) (82, 42, 11) (45, 12, 5) (178, 33, 25) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_4 : boxCertOK win8 (45, 12, 5) (144, 22, 22) (45, 12, 5) (123, 42, 25) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_5 : boxCertOK win8 (45, 12, 5) (54, 22, 22) (45, 12, 5) (158, 42, 19) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_6 : boxCertOK win8 (45, 12, 5) (54, 22, 5) (45, 12, 5) (155, 42, 25) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_7 : boxCertOK win8 (45, 12, 5) (22, 22, 5) (45, 12, 5) (158, 40, 25) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_8 : boxCertOK win8 (22, 15, 5) (22, 15, 5) (158, 42, 25) (158, 42, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_9 : boxCertOK win8 (45, 12, 5) (19, 19, 19) (45, 12, 5) (178, 42, 16) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_10 : boxCertOK win8 (45, 12, 5) (19, 19, 8) (45, 12, 5) (168, 42, 21) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_11 : boxCertOK win8 (9, 9, 8) (9, 9, 8) (178, 42, 21) (178, 42, 21) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_12 : boxCertOK win8 (19, 19, 3) (19, 19, 3) (160, 42, 23) (160, 42, 23) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_13 : boxCertOK win8 (19, 19, 1) (19, 19, 1) (160, 42, 25) (160, 42, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_14 : boxCertOK win8 (17, 17, 3) (17, 17, 3) (178, 42, 25) (178, 42, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_15 : boxCertOK win8 (45, 12, 5) (135, 13, 13) (45, 12, 5) (109, 56, 25) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_16 : boxCertOK win8 (45, 12, 5) (68, 13, 13) (45, 12, 5) (170, 51, 14) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_17 : boxCertOK win8 (45, 12, 5) (68, 4, 4) (45, 12, 5) (170, 56, 14) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_18 : boxCertOK win8 (45, 12, 5) (68, 13, 10) (45, 12, 5) (124, 54, 25) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_19 : boxCertOK win8 (45, 12, 5) (53, 13, 10) (45, 12, 5) (169, 52, 15) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_20 : boxCertOK win8 (45, 12, 5) (53, 13, 9) (45, 12, 5) (127, 52, 25) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_21 : boxCertOK win8 (45, 12, 5) (50, 13, 9) (45, 12, 5) (165, 51, 16) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_22 : boxCertOK win8 (45, 12, 5) (50, 13, 8) (45, 12, 5) (129, 51, 25) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_23 : boxCertOK win8 (45, 12, 5) (48, 13, 8) (45, 12, 5) (130, 50, 25) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_24 : boxCertOK win8 (48, 5, 5) (48, 5, 5) (130, 51, 25) (130, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_25 : boxCertOK win8 (45, 12, 5) (47, 13, 8) (45, 12, 5) (162, 50, 17) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_26 : boxCertOK win8 (45, 12, 5) (47, 13, 7) (45, 12, 5) (158, 50, 18) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_27 : boxCertOK win8 (45, 12, 5) (47, 13, 6) (45, 12, 5) (132, 50, 25) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_28 : boxCertOK win8 (45, 12, 5) (45, 13, 6) (45, 12, 5) (154, 43, 24) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_29 : boxCertOK win8 (45, 12, 5) (45, 12, 6) (45, 12, 5) (151, 50, 19) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_30 : boxCertOK win8 (45, 12, 5) (45, 12, 5) (45, 12, 5) (147, 45, 24) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_31 : boxCertOK win8 (45, 12, 5) (45, 10, 5) (45, 12, 5) (143, 49, 22) 84 1 179 19 false = true := by decide +kernel
private theorem box_8_32 : boxCertOK win8 (34, 10, 5) (34, 10, 5) (147, 49, 22) (147, 49, 22) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_33 : boxCertOK win8 (45, 10, 2) (45, 10, 2) (147, 47, 24) (147, 47, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_34 : boxCertOK win8 (45, 8, 2) (45, 8, 2) (147, 49, 24) (147, 49, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_35 : boxCertOK win8 (30, 12, 5) (30, 12, 5) (148, 49, 21) (148, 49, 21) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_36 : boxCertOK win8 (30, 12, 3) (30, 12, 3) (148, 49, 24) (148, 49, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_37 : boxCertOK win8 (45, 6, 5) (45, 6, 5) (137, 50, 24) (137, 50, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_38 : boxCertOK win8 (40, 6, 5) (40, 6, 5) (148, 50, 24) (148, 50, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_39 : boxCertOK win8 (29, 12, 5) (29, 12, 5) (151, 45, 24) (151, 45, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_40 : boxCertOK win8 (29, 10, 5) (29, 10, 5) (151, 47, 24) (151, 47, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_41 : boxCertOK win8 (29, 8, 5) (29, 8, 5) (151, 50, 24) (151, 50, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_42 : boxCertOK win8 (26, 12, 6) (26, 12, 6) (154, 50, 19) (154, 50, 19) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_43 : boxCertOK win8 (26, 12, 5) (26, 12, 5) (154, 50, 20) (154, 50, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_44 : boxCertOK win8 (26, 12, 4) (26, 12, 4) (154, 50, 24) (154, 50, 24) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_45 : boxCertOK win8 (45, 13, 0) (45, 13, 0) (139, 46, 25) (139, 46, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_46 : boxCertOK win8 (45, 9, 0) (45, 9, 0) (139, 50, 25) (139, 50, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_47 : boxCertOK win8 (38, 13, 0) (38, 13, 0) (154, 46, 25) (154, 46, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_48 : boxCertOK win8 (38, 9, 0) (38, 9, 0) (154, 50, 25) (154, 50, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_49 : boxCertOK win8 (23, 13, 6) (23, 13, 6) (158, 46, 20) (158, 46, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_50 : boxCertOK win8 (23, 9, 6) (23, 9, 6) (158, 50, 20) (158, 50, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_51 : boxCertOK win8 (23, 13, 4) (23, 13, 4) (158, 46, 25) (158, 46, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_52 : boxCertOK win8 (23, 9, 4) (23, 9, 4) (158, 50, 25) (158, 50, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_53 : boxCertOK win8 (19, 13, 7) (19, 13, 7) (162, 46, 20) (162, 46, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_54 : boxCertOK win8 (19, 9, 7) (19, 9, 7) (162, 50, 20) (162, 50, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_55 : boxCertOK win8 (19, 13, 4) (19, 13, 4) (160, 50, 25) (160, 50, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_56 : boxCertOK win8 (17, 13, 4) (17, 13, 4) (162, 50, 25) (162, 50, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_57 : boxCertOK win8 (47, 5, 5) (47, 5, 5) (140, 51, 20) (140, 51, 20) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_58 : boxCertOK win8 (47, 5, 4) (47, 5, 4) (140, 51, 25) (140, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_59 : boxCertOK win8 (37, 5, 5) (37, 5, 5) (151, 51, 25) (151, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_60 : boxCertOK win8 (26, 5, 5) (26, 5, 5) (162, 51, 25) (162, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_61 : boxCertOK win8 (15, 13, 8) (15, 13, 8) (165, 46, 19) (165, 46, 19) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_62 : boxCertOK win8 (15, 9, 8) (15, 9, 8) (165, 51, 19) (165, 51, 19) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_63 : boxCertOK win8 (15, 13, 5) (15, 13, 5) (165, 51, 22) (165, 51, 22) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_64 : boxCertOK win8 (15, 13, 2) (15, 13, 2) (165, 51, 25) (165, 51, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_65 : boxCertOK win8 (50, 4, 4) (50, 4, 4) (133, 52, 25) (133, 52, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_66 : boxCertOK win8 (44, 4, 4) (44, 4, 4) (139, 52, 25) (139, 52, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_67 : boxCertOK win8 (38, 4, 4) (38, 4, 4) (152, 52, 25) (152, 52, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_68 : boxCertOK win8 (25, 4, 4) (25, 4, 4) (165, 52, 25) (165, 52, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_69 : boxCertOK win8 (12, 12, 9) (12, 12, 9) (169, 47, 19) (169, 47, 19) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_70 : boxCertOK win8 (12, 8, 8) (12, 8, 8) (169, 52, 19) (169, 52, 19) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_71 : boxCertOK win8 (12, 12, 5) (12, 12, 5) (169, 47, 25) (169, 47, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_72 : boxCertOK win8 (12, 8, 5) (12, 8, 5) (169, 52, 25) (169, 52, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_73 : boxCertOK win8 (53, 3, 3) (53, 3, 3) (138, 54, 25) (138, 54, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_74 : boxCertOK win8 (39, 3, 3) (39, 3, 3) (169, 53, 25) (169, 53, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_75 : boxCertOK win8 (39, 2, 2) (39, 2, 2) (169, 54, 25) (169, 54, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_76 : boxCertOK win8 (8, 8, 8) (8, 8, 8) (170, 48, 25) (170, 48, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_77 : boxCertOK win8 (8, 7, 7) (8, 7, 7) (170, 54, 25) (170, 54, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_78 : boxCertOK win8 (68, 1, 1) (68, 1, 1) (119, 56, 25) (119, 56, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_79 : boxCertOK win8 (58, 1, 1) (58, 1, 1) (129, 56, 25) (129, 56, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_80 : boxCertOK win8 (48, 1, 1) (48, 1, 1) (170, 55, 25) (170, 55, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_81 : boxCertOK win8 (48, 0, 0) (48, 0, 0) (170, 56, 25) (170, 56, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_82 : boxCertOK win8 (7, 7, 7) (7, 7, 7) (174, 56, 25) (174, 56, 25) 179 19 179 19 true = true := by decide +kernel
private theorem box_8_83 : boxCertOK win8 (3, 3, 3) (3, 3, 3) (178, 56, 25) (178, 56, 25) 179 19 179 19 true = true := by decide +kernel

theorem cover_win8 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (178, 56, 25)) : CoverAt win8 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 178 ∧ S.2.1 + H.2.1 ≤ 56 ∧ S.2.2 + H.2.2 ≤ 25 := hc
  by_cases hsplit0 : S.2.1 ≤ 42
  · by_cases hsplit0 : S.2.1 ≤ 33
    · by_cases hsplit0 : S.2.2 ≤ 13
      · by_cases hsplit0 : S.2.1 ≤ 16
        · exact ⟨(178, 16, 13), (178, 56, 25),
            ⟨by change S.1 ≤ 178; omega, by change S.2.1 ≤ 16; omega, by change S.2.2 ≤ 13; omega⟩,
            ⟨by change H.1 ≤ 178; omega, by change H.2.1 ≤ 56; omega, by change H.2.2 ≤ 25; omega⟩, Or.inl box_8_0⟩
        · exact ⟨(178, 33, 13), (161, 39, 25),
            ⟨by change S.1 ≤ 178; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 13; omega⟩,
            ⟨by change H.1 ≤ 161; omega, by change H.2.1 ≤ 39; omega, by change H.2.2 ≤ 25; omega⟩, Or.inl box_8_1⟩
      · by_cases hsplit2 : S.1 ≤ 95
        · exact ⟨(95, 33, 25), (164, 42, 11),
            ⟨by change S.1 ≤ 95; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 25; omega⟩,
            ⟨by change H.1 ≤ 164; omega, by change H.2.1 ≤ 42; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_8_2⟩
        · exact ⟨(178, 33, 25), (82, 42, 11),
            ⟨by change S.1 ≤ 178; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 25; omega⟩,
            ⟨by change H.1 ≤ 82; omega, by change H.2.1 ≤ 42; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_8_3⟩
    · by_cases hsplit4 : S.1 ≤ 158
      · by_cases hsplit4 : S.1 ≤ 123
        · exact ⟨(123, 42, 25), (144, 22, 22),
            ⟨by change S.1 ≤ 123; omega, by change S.2.1 ≤ 42; omega, by change S.2.2 ≤ 25; omega⟩,
            ⟨by change H.1 ≤ 144; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 22; omega⟩, Or.inl box_8_4⟩
        · by_cases hsplit5 : S.2.2 ≤ 19
          · exact ⟨(158, 42, 19), (54, 22, 22),
              ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 42; omega, by change S.2.2 ≤ 19; omega⟩,
              ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 22; omega⟩, Or.inl box_8_5⟩
          · by_cases hsplit6 : S.1 ≤ 155
            · exact ⟨(155, 42, 25), (54, 22, 5),
                ⟨by change S.1 ≤ 155; omega, by change S.2.1 ≤ 42; omega, by change S.2.2 ≤ 25; omega⟩,
                ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_8_6⟩
            · by_cases hsplit7 : S.2.1 ≤ 40
              · exact ⟨(158, 40, 25), (22, 22, 5),
                  ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 25; omega⟩,
                  ⟨by change H.1 ≤ 22; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_8_7⟩
              · exact ⟨(158, 42, 25), (22, 15, 5),
                  ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 42; omega, by change S.2.2 ≤ 25; omega⟩,
                  ⟨by change H.1 ≤ 22; omega, by change H.2.1 ≤ 15; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_8⟩
      · by_cases hsplit9 : S.2.2 ≤ 21
        · by_cases hsplit9 : S.2.2 ≤ 16
          · exact ⟨(178, 42, 16), (19, 19, 19),
              ⟨by change S.1 ≤ 178; omega, by change S.2.1 ≤ 42; omega, by change S.2.2 ≤ 16; omega⟩,
              ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 19; omega⟩, Or.inl box_8_9⟩
          · by_cases hsplit10 : S.1 ≤ 168
            · exact ⟨(168, 42, 21), (19, 19, 8),
                ⟨by change S.1 ≤ 168; omega, by change S.2.1 ≤ 42; omega, by change S.2.2 ≤ 21; omega⟩,
                ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_8_10⟩
            · exact ⟨(178, 42, 21), (9, 9, 8),
                ⟨by change S.1 ≤ 178; omega, by change S.2.1 ≤ 42; omega, by change S.2.2 ≤ 21; omega⟩,
                ⟨by change H.1 ≤ 9; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_8_11⟩
        · by_cases hsplit12 : S.1 ≤ 160
          · by_cases hsplit12 : S.2.2 ≤ 23
            · exact ⟨(160, 42, 23), (19, 19, 3),
                ⟨by change S.1 ≤ 160; omega, by change S.2.1 ≤ 42; omega, by change S.2.2 ≤ 23; omega⟩,
                ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_8_12⟩
            · exact ⟨(160, 42, 25), (19, 19, 1),
                ⟨by change S.1 ≤ 160; omega, by change S.2.1 ≤ 42; omega, by change S.2.2 ≤ 25; omega⟩,
                ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_8_13⟩
          · exact ⟨(178, 42, 25), (17, 17, 3),
              ⟨by change S.1 ≤ 178; omega, by change S.2.1 ≤ 42; omega, by change S.2.2 ≤ 25; omega⟩,
              ⟨by change H.1 ≤ 17; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_8_14⟩
  · by_cases hsplit15 : S.1 ≤ 109
    · exact ⟨(109, 56, 25), (135, 13, 13),
        ⟨by change S.1 ≤ 109; omega, by change S.2.1 ≤ 56; omega, by change S.2.2 ≤ 25; omega⟩,
        ⟨by change H.1 ≤ 135; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 13; omega⟩, Or.inl box_8_15⟩
    · by_cases hsplit16 : S.1 ≤ 170
      · by_cases hsplit16 : S.2.2 ≤ 14
        · by_cases hsplit16 : S.2.1 ≤ 51
          · exact ⟨(170, 51, 14), (68, 13, 13),
              ⟨by change S.1 ≤ 170; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 14; omega⟩,
              ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 13; omega⟩, Or.inl box_8_16⟩
          · exact ⟨(170, 56, 14), (68, 4, 4),
              ⟨by change S.1 ≤ 170; omega, by change S.2.1 ≤ 56; omega, by change S.2.2 ≤ 14; omega⟩,
              ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inl box_8_17⟩
        · by_cases hsplit18 : S.2.1 ≤ 54
          · by_cases hsplit18 : S.1 ≤ 169
            · by_cases hsplit18 : S.1 ≤ 124
              · exact ⟨(124, 54, 25), (68, 13, 10),
                  ⟨by change S.1 ≤ 124; omega, by change S.2.1 ≤ 54; omega, by change S.2.2 ≤ 25; omega⟩,
                  ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 10; omega⟩, Or.inl box_8_18⟩
              · by_cases hsplit19 : S.2.1 ≤ 52
                · by_cases hsplit19 : S.2.2 ≤ 15
                  · exact ⟨(169, 52, 15), (53, 13, 10),
                      ⟨by change S.1 ≤ 169; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 15; omega⟩,
                      ⟨by change H.1 ≤ 53; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 10; omega⟩, Or.inl box_8_19⟩
                  · by_cases hsplit20 : S.1 ≤ 165
                    · by_cases hsplit20 : S.1 ≤ 127
                      · exact ⟨(127, 52, 25), (53, 13, 9),
                          ⟨by change S.1 ≤ 127; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                          ⟨by change H.1 ≤ 53; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_8_20⟩
                      · by_cases hsplit21 : S.2.1 ≤ 51
                        · by_cases hsplit21 : S.2.2 ≤ 16
                          · exact ⟨(165, 51, 16), (50, 13, 9),
                              ⟨by change S.1 ≤ 165; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 16; omega⟩,
                              ⟨by change H.1 ≤ 50; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_8_21⟩
                          · by_cases hsplit22 : S.1 ≤ 162
                            · by_cases hsplit22 : S.1 ≤ 129
                              · exact ⟨(129, 51, 25), (50, 13, 8),
                                  ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                  ⟨by change H.1 ≤ 50; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_8_22⟩
                              · by_cases hsplit23 : S.1 ≤ 130
                                · by_cases hsplit23 : S.2.1 ≤ 50
                                  · exact ⟨(130, 50, 25), (48, 13, 8),
                                      ⟨by change S.1 ≤ 130; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 25; omega⟩,
                                      ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_8_23⟩
                                  · exact ⟨(130, 51, 25), (48, 5, 5),
                                      ⟨by change S.1 ≤ 130; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                      ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_24⟩
                                · by_cases hsplit25 : S.2.1 ≤ 50
                                  · by_cases hsplit25 : S.2.2 ≤ 17
                                    · exact ⟨(162, 50, 17), (47, 13, 8),
                                        ⟨by change S.1 ≤ 162; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 17; omega⟩,
                                        ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_8_25⟩
                                    · by_cases hsplit26 : S.1 ≤ 158
                                      · by_cases hsplit26 : S.2.2 ≤ 18
                                        · exact ⟨(158, 50, 18), (47, 13, 7),
                                            ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 18; omega⟩,
                                            ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_8_26⟩
                                        · by_cases hsplit27 : S.1 ≤ 154
                                          · by_cases hsplit27 : S.1 ≤ 132
                                            · exact ⟨(132, 50, 25), (47, 13, 6),
                                                ⟨by change S.1 ≤ 132; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 25; omega⟩,
                                                ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 6; omega⟩, Or.inl box_8_27⟩
                                            · by_cases hsplit28 : S.2.2 ≤ 24
                                              · by_cases hsplit28 : S.2.1 ≤ 43
                                                · exact ⟨(154, 43, 24), (45, 13, 6),
                                                    ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 24; omega⟩,
                                                    ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 6; omega⟩, Or.inl box_8_28⟩
                                                · by_cases hsplit29 : S.1 ≤ 151
                                                  · by_cases hsplit29 : S.2.2 ≤ 19
                                                    · exact ⟨(151, 50, 19), (45, 12, 6),
                                                        ⟨by change S.1 ≤ 151; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 19; omega⟩,
                                                        ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 6; omega⟩, Or.inl box_8_29⟩
                                                    · by_cases hsplit30 : S.1 ≤ 148
                                                      · by_cases hsplit30 : S.2.1 ≤ 49
                                                        · by_cases hsplit30 : S.1 ≤ 147
                                                          · by_cases hsplit30 : S.2.1 ≤ 45
                                                            · exact ⟨(147, 45, 24), (45, 12, 5),
                                                                ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 24; omega⟩,
                                                                ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_8_30⟩
                                                            · by_cases hsplit31 : S.2.2 ≤ 22
                                                              · by_cases hsplit31 : S.1 ≤ 143
                                                                · exact ⟨(143, 49, 22), (45, 10, 5),
                                                                    ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 49; omega, by change S.2.2 ≤ 22; omega⟩,
                                                                    ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 5; omega⟩, Or.inl box_8_31⟩
                                                                · exact ⟨(147, 49, 22), (34, 10, 5),
                                                                    ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 49; omega, by change S.2.2 ≤ 22; omega⟩,
                                                                    ⟨by change H.1 ≤ 34; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_32⟩
                                                              · by_cases hsplit33 : S.2.1 ≤ 47
                                                                · exact ⟨(147, 47, 24), (45, 10, 2),
                                                                    ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 24; omega⟩,
                                                                    ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_8_33⟩
                                                                · exact ⟨(147, 49, 24), (45, 8, 2),
                                                                    ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 49; omega, by change S.2.2 ≤ 24; omega⟩,
                                                                    ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_8_34⟩
                                                          · by_cases hsplit35 : S.2.2 ≤ 21
                                                            · exact ⟨(148, 49, 21), (30, 12, 5),
                                                                ⟨by change S.1 ≤ 148; omega, by change S.2.1 ≤ 49; omega, by change S.2.2 ≤ 21; omega⟩,
                                                                ⟨by change H.1 ≤ 30; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_35⟩
                                                            · exact ⟨(148, 49, 24), (30, 12, 3),
                                                                ⟨by change S.1 ≤ 148; omega, by change S.2.1 ≤ 49; omega, by change S.2.2 ≤ 24; omega⟩,
                                                                ⟨by change H.1 ≤ 30; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_8_36⟩
                                                        · by_cases hsplit37 : S.1 ≤ 137
                                                          · exact ⟨(137, 50, 24), (45, 6, 5),
                                                              ⟨by change S.1 ≤ 137; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 24; omega⟩,
                                                              ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 6; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_37⟩
                                                          · exact ⟨(148, 50, 24), (40, 6, 5),
                                                              ⟨by change S.1 ≤ 148; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 24; omega⟩,
                                                              ⟨by change H.1 ≤ 40; omega, by change H.2.1 ≤ 6; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_38⟩
                                                      · by_cases hsplit39 : S.2.1 ≤ 45
                                                        · exact ⟨(151, 45, 24), (29, 12, 5),
                                                            ⟨by change S.1 ≤ 151; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 24; omega⟩,
                                                            ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_39⟩
                                                        · by_cases hsplit40 : S.2.1 ≤ 47
                                                          · exact ⟨(151, 47, 24), (29, 10, 5),
                                                              ⟨by change S.1 ≤ 151; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 24; omega⟩,
                                                              ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_40⟩
                                                          · exact ⟨(151, 50, 24), (29, 8, 5),
                                                              ⟨by change S.1 ≤ 151; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 24; omega⟩,
                                                              ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_41⟩
                                                  · by_cases hsplit42 : S.2.2 ≤ 20
                                                    · by_cases hsplit42 : S.2.2 ≤ 19
                                                      · exact ⟨(154, 50, 19), (26, 12, 6),
                                                          ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 19; omega⟩,
                                                          ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_8_42⟩
                                                      · exact ⟨(154, 50, 20), (26, 12, 5),
                                                          ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 20; omega⟩,
                                                          ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_43⟩
                                                    · exact ⟨(154, 50, 24), (26, 12, 4),
                                                        ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 24; omega⟩,
                                                        ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_8_44⟩
                                              · by_cases hsplit45 : S.1 ≤ 139
                                                · by_cases hsplit45 : S.2.1 ≤ 46
                                                  · exact ⟨(139, 46, 25), (45, 13, 0),
                                                      ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 25; omega⟩,
                                                      ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_8_45⟩
                                                  · exact ⟨(139, 50, 25), (45, 9, 0),
                                                      ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 25; omega⟩,
                                                      ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_8_46⟩
                                                · by_cases hsplit47 : S.2.1 ≤ 46
                                                  · exact ⟨(154, 46, 25), (38, 13, 0),
                                                      ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 25; omega⟩,
                                                      ⟨by change H.1 ≤ 38; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_8_47⟩
                                                  · exact ⟨(154, 50, 25), (38, 9, 0),
                                                      ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 25; omega⟩,
                                                      ⟨by change H.1 ≤ 38; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_8_48⟩
                                          · by_cases hsplit49 : S.2.2 ≤ 20
                                            · by_cases hsplit49 : S.2.1 ≤ 46
                                              · exact ⟨(158, 46, 20), (23, 13, 6),
                                                  ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
                                                  ⟨by change H.1 ≤ 23; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_8_49⟩
                                              · exact ⟨(158, 50, 20), (23, 9, 6),
                                                  ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 20; omega⟩,
                                                  ⟨by change H.1 ≤ 23; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_8_50⟩
                                            · by_cases hsplit51 : S.2.1 ≤ 46
                                              · exact ⟨(158, 46, 25), (23, 13, 4),
                                                  ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 25; omega⟩,
                                                  ⟨by change H.1 ≤ 23; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_8_51⟩
                                              · exact ⟨(158, 50, 25), (23, 9, 4),
                                                  ⟨by change S.1 ≤ 158; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 25; omega⟩,
                                                  ⟨by change H.1 ≤ 23; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_8_52⟩
                                      · by_cases hsplit53 : S.2.2 ≤ 20
                                        · by_cases hsplit53 : S.2.1 ≤ 46
                                          · exact ⟨(162, 46, 20), (19, 13, 7),
                                              ⟨by change S.1 ≤ 162; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
                                              ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_8_53⟩
                                          · exact ⟨(162, 50, 20), (19, 9, 7),
                                              ⟨by change S.1 ≤ 162; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 20; omega⟩,
                                              ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_8_54⟩
                                        · by_cases hsplit55 : S.1 ≤ 160
                                          · exact ⟨(160, 50, 25), (19, 13, 4),
                                              ⟨by change S.1 ≤ 160; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 25; omega⟩,
                                              ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_8_55⟩
                                          · exact ⟨(162, 50, 25), (17, 13, 4),
                                              ⟨by change S.1 ≤ 162; omega, by change S.2.1 ≤ 50; omega, by change S.2.2 ≤ 25; omega⟩,
                                              ⟨by change H.1 ≤ 17; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_8_56⟩
                                  · by_cases hsplit57 : S.1 ≤ 140
                                    · by_cases hsplit57 : S.2.2 ≤ 20
                                      · exact ⟨(140, 51, 20), (47, 5, 5),
                                          ⟨by change S.1 ≤ 140; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 20; omega⟩,
                                          ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_57⟩
                                      · exact ⟨(140, 51, 25), (47, 5, 4),
                                          ⟨by change S.1 ≤ 140; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                          ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_8_58⟩
                                    · by_cases hsplit59 : S.1 ≤ 151
                                      · exact ⟨(151, 51, 25), (37, 5, 5),
                                          ⟨by change S.1 ≤ 151; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                          ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_59⟩
                                      · exact ⟨(162, 51, 25), (26, 5, 5),
                                          ⟨by change S.1 ≤ 162; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                          ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_60⟩
                            · by_cases hsplit61 : S.2.2 ≤ 19
                              · by_cases hsplit61 : S.2.1 ≤ 46
                                · exact ⟨(165, 46, 19), (15, 13, 8),
                                    ⟨by change S.1 ≤ 165; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 19; omega⟩,
                                    ⟨by change H.1 ≤ 15; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_8_61⟩
                                · exact ⟨(165, 51, 19), (15, 9, 8),
                                    ⟨by change S.1 ≤ 165; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 19; omega⟩,
                                    ⟨by change H.1 ≤ 15; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_8_62⟩
                              · by_cases hsplit63 : S.2.2 ≤ 22
                                · exact ⟨(165, 51, 22), (15, 13, 5),
                                    ⟨by change S.1 ≤ 165; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 22; omega⟩,
                                    ⟨by change H.1 ≤ 15; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_63⟩
                                · exact ⟨(165, 51, 25), (15, 13, 2),
                                    ⟨by change S.1 ≤ 165; omega, by change S.2.1 ≤ 51; omega, by change S.2.2 ≤ 25; omega⟩,
                                    ⟨by change H.1 ≤ 15; omega, by change H.2.1 ≤ 13; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_8_64⟩
                        · by_cases hsplit65 : S.1 ≤ 139
                          · by_cases hsplit65 : S.1 ≤ 133
                            · exact ⟨(133, 52, 25), (50, 4, 4),
                                ⟨by change S.1 ≤ 133; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                                ⟨by change H.1 ≤ 50; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_8_65⟩
                            · exact ⟨(139, 52, 25), (44, 4, 4),
                                ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                                ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_8_66⟩
                          · by_cases hsplit67 : S.1 ≤ 152
                            · exact ⟨(152, 52, 25), (38, 4, 4),
                                ⟨by change S.1 ≤ 152; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                                ⟨by change H.1 ≤ 38; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_8_67⟩
                            · exact ⟨(165, 52, 25), (25, 4, 4),
                                ⟨by change S.1 ≤ 165; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                                ⟨by change H.1 ≤ 25; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_8_68⟩
                    · by_cases hsplit69 : S.2.2 ≤ 19
                      · by_cases hsplit69 : S.2.1 ≤ 47
                        · exact ⟨(169, 47, 19), (12, 12, 9),
                            ⟨by change S.1 ≤ 169; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 19; omega⟩,
                            ⟨by change H.1 ≤ 12; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_8_69⟩
                        · exact ⟨(169, 52, 19), (12, 8, 8),
                            ⟨by change S.1 ≤ 169; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 19; omega⟩,
                            ⟨by change H.1 ≤ 12; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_8_70⟩
                      · by_cases hsplit71 : S.2.1 ≤ 47
                        · exact ⟨(169, 47, 25), (12, 12, 5),
                            ⟨by change S.1 ≤ 169; omega, by change S.2.1 ≤ 47; omega, by change S.2.2 ≤ 25; omega⟩,
                            ⟨by change H.1 ≤ 12; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_71⟩
                        · exact ⟨(169, 52, 25), (12, 8, 5),
                            ⟨by change S.1 ≤ 169; omega, by change S.2.1 ≤ 52; omega, by change S.2.2 ≤ 25; omega⟩,
                            ⟨by change H.1 ≤ 12; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_8_72⟩
                · by_cases hsplit73 : S.1 ≤ 138
                  · exact ⟨(138, 54, 25), (53, 3, 3),
                      ⟨by change S.1 ≤ 138; omega, by change S.2.1 ≤ 54; omega, by change S.2.2 ≤ 25; omega⟩,
                      ⟨by change H.1 ≤ 53; omega, by change H.2.1 ≤ 3; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_8_73⟩
                  · by_cases hsplit74 : S.2.1 ≤ 53
                    · exact ⟨(169, 53, 25), (39, 3, 3),
                        ⟨by change S.1 ≤ 169; omega, by change S.2.1 ≤ 53; omega, by change S.2.2 ≤ 25; omega⟩,
                        ⟨by change H.1 ≤ 39; omega, by change H.2.1 ≤ 3; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_8_74⟩
                    · exact ⟨(169, 54, 25), (39, 2, 2),
                        ⟨by change S.1 ≤ 169; omega, by change S.2.1 ≤ 54; omega, by change S.2.2 ≤ 25; omega⟩,
                        ⟨by change H.1 ≤ 39; omega, by change H.2.1 ≤ 2; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_8_75⟩
            · by_cases hsplit76 : S.2.1 ≤ 48
              · exact ⟨(170, 48, 25), (8, 8, 8),
                  ⟨by change S.1 ≤ 170; omega, by change S.2.1 ≤ 48; omega, by change S.2.2 ≤ 25; omega⟩,
                  ⟨by change H.1 ≤ 8; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_8_76⟩
              · exact ⟨(170, 54, 25), (8, 7, 7),
                  ⟨by change S.1 ≤ 170; omega, by change S.2.1 ≤ 54; omega, by change S.2.2 ≤ 25; omega⟩,
                  ⟨by change H.1 ≤ 8; omega, by change H.2.1 ≤ 7; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_8_77⟩
          · by_cases hsplit78 : S.1 ≤ 129
            · by_cases hsplit78 : S.1 ≤ 119
              · exact ⟨(119, 56, 25), (68, 1, 1),
                  ⟨by change S.1 ≤ 119; omega, by change S.2.1 ≤ 56; omega, by change S.2.2 ≤ 25; omega⟩,
                  ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 1; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_8_78⟩
              · exact ⟨(129, 56, 25), (58, 1, 1),
                  ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 56; omega, by change S.2.2 ≤ 25; omega⟩,
                  ⟨by change H.1 ≤ 58; omega, by change H.2.1 ≤ 1; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_8_79⟩
            · by_cases hsplit80 : S.2.1 ≤ 55
              · exact ⟨(170, 55, 25), (48, 1, 1),
                  ⟨by change S.1 ≤ 170; omega, by change S.2.1 ≤ 55; omega, by change S.2.2 ≤ 25; omega⟩,
                  ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 1; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_8_80⟩
              · exact ⟨(170, 56, 25), (48, 0, 0),
                  ⟨by change S.1 ≤ 170; omega, by change S.2.1 ≤ 56; omega, by change S.2.2 ≤ 25; omega⟩,
                  ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 0; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_8_81⟩
      · by_cases hsplit82 : S.1 ≤ 174
        · exact ⟨(174, 56, 25), (7, 7, 7),
            ⟨by change S.1 ≤ 174; omega, by change S.2.1 ≤ 56; omega, by change S.2.2 ≤ 25; omega⟩,
            ⟨by change H.1 ≤ 7; omega, by change H.2.1 ≤ 7; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_8_82⟩
        · exact ⟨(178, 56, 25), (3, 3, 3),
            ⟨by change S.1 ≤ 178; omega, by change S.2.1 ≤ 56; omega, by change S.2.2 ≤ 25; omega⟩,
            ⟨by change H.1 ≤ 3; omega, by change H.2.1 ≤ 3; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_8_83⟩

end

end Koala7000.MiddleWindow7000
