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

private theorem box_3_0 : boxCertOK win3 (61, 19, 8) (144, 45, 20) (61, 19, 8) (64, 28, 6) 76 1 129 12 false = true := by decide +kernel
private theorem box_3_1 : boxCertOK win3 (61, 19, 8) (79, 45, 20) (61, 19, 8) (129, 28, 6) 76 1 129 12 false = true := by decide +kernel
private theorem box_3_2 : boxCertOK win3 (61, 19, 8) (137, 38, 13) (61, 19, 8) (96, 28, 12) 76 1 129 12 false = true := by decide +kernel
private theorem box_3_3 : boxCertOK win3 (61, 19, 8) (47, 38, 13) (61, 19, 8) (118, 25, 12) 76 1 129 12 false = true := by decide +kernel
private theorem box_3_4 : boxCertOK win3 (61, 19, 8) (47, 19, 13) (61, 19, 8) (107, 28, 12) 76 1 129 12 false = true := by decide +kernel
private theorem box_3_5 : boxCertOK win3 (36, 19, 13) (36, 19, 13) (118, 28, 12) (118, 28, 12) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_6 : boxCertOK win3 (25, 25, 13) (25, 25, 13) (119, 28, 9) (119, 28, 9) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_7 : boxCertOK win3 (25, 25, 10) (25, 25, 10) (119, 28, 12) (119, 28, 12) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_8 : boxCertOK win3 (24, 24, 13) (24, 24, 13) (129, 28, 12) (129, 28, 12) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_9 : boxCertOK win3 (61, 19, 8) (131, 32, 7) (61, 19, 8) (80, 28, 20) 76 1 129 12 false = true := by decide +kernel
private theorem box_3_10 : boxCertOK win3 (61, 19, 8) (63, 32, 7) (61, 19, 8) (112, 22, 18) 76 1 129 12 false = true := by decide +kernel
private theorem box_3_11 : boxCertOK win3 (61, 19, 8) (63, 22, 7) (61, 19, 8) (95, 26, 18) 76 1 129 12 false = true := by decide +kernel
private theorem box_3_12 : boxCertOK win3 (48, 22, 7) (48, 22, 7) (112, 26, 18) (112, 26, 18) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_13 : boxCertOK win3 (31, 31, 7) (31, 31, 7) (114, 19, 18) (114, 19, 18) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_14 : boxCertOK win3 (31, 25, 7) (31, 25, 7) (114, 26, 18) (114, 26, 18) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_15 : boxCertOK win3 (63, 26, 1) (63, 26, 1) (97, 26, 20) (97, 26, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_16 : boxCertOK win3 (46, 26, 1) (46, 26, 1) (114, 26, 20) (114, 26, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_17 : boxCertOK win3 (63, 18, 7) (63, 18, 7) (96, 28, 20) (96, 28, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_18 : boxCertOK win3 (47, 18, 7) (47, 18, 7) (114, 28, 20) (114, 28, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_19 : boxCertOK win3 (29, 29, 7) (29, 29, 7) (129, 28, 20) (129, 28, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_20 : boxCertOK win3 (61, 19, 8) (115, 16, 16) (61, 19, 8) (63, 41, 20) 76 1 129 12 false = true := by decide +kernel
private theorem box_3_21 : boxCertOK win3 (61, 19, 8) (80, 16, 16) (61, 19, 8) (108, 36, 8) 76 1 129 12 false = true := by decide +kernel
private theorem box_3_22 : boxCertOK win3 (61, 19, 8) (80, 16, 11) (61, 19, 8) (75, 36, 16) 76 1 129 12 false = true := by decide +kernel
private theorem box_3_23 : boxCertOK win3 (61, 19, 8) (68, 16, 11) (61, 19, 8) (88, 34, 12) 76 1 129 12 false = true := by decide +kernel
private theorem box_3_24 : boxCertOK win3 (68, 10, 10) (68, 10, 10) (88, 36, 12) (88, 36, 12) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_25 : boxCertOK win3 (68, 16, 7) (68, 16, 7) (88, 36, 13) (88, 36, 13) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_26 : boxCertOK win3 (68, 16, 6) (68, 16, 6) (88, 36, 16) (88, 36, 16) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_27 : boxCertOK win3 (55, 16, 11) (55, 16, 11) (91, 36, 12) (91, 36, 12) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_28 : boxCertOK win3 (55, 16, 7) (55, 16, 7) (91, 36, 16) (91, 36, 16) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_29 : boxCertOK win3 (52, 16, 11) (52, 16, 11) (108, 36, 12) (108, 36, 12) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_30 : boxCertOK win3 (52, 16, 7) (52, 16, 7) (108, 36, 16) (108, 36, 16) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_31 : boxCertOK win3 (80, 16, 3) (80, 16, 3) (80, 36, 17) (80, 36, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_32 : boxCertOK win3 (63, 16, 3) (63, 16, 3) (108, 36, 17) (108, 36, 17) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_33 : boxCertOK win3 (80, 16, 2) (80, 16, 2) (85, 36, 20) (85, 36, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_34 : boxCertOK win3 (58, 16, 2) (58, 16, 2) (108, 36, 20) (108, 36, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_35 : boxCertOK win3 (80, 8, 8) (80, 8, 8) (77, 41, 20) (77, 41, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_36 : boxCertOK win3 (66, 8, 8) (66, 8, 8) (108, 41, 20) (108, 41, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_37 : boxCertOK win3 (35, 16, 16) (35, 16, 16) (113, 41, 8) (113, 41, 8) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_38 : boxCertOK win3 (35, 16, 11) (35, 16, 11) (113, 41, 20) (113, 41, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_39 : boxCertOK win3 (102, 3, 3) (102, 3, 3) (77, 45, 20) (77, 45, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_40 : boxCertOK win3 (66, 3, 3) (66, 3, 3) (113, 45, 20) (113, 45, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_41 : boxCertOK win3 (30, 16, 16) (30, 16, 16) (129, 45, 8) (129, 45, 8) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_42 : boxCertOK win3 (30, 16, 11) (30, 16, 11) (121, 45, 20) (121, 45, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_43 : boxCertOK win3 (22, 16, 11) (22, 16, 11) (129, 45, 20) (129, 45, 20) 129 12 129 12 true = true := by decide +kernel
private theorem box_3_44 : boxCertOK win3 (14, 14, 14) (14, 14, 14) (144, 45, 20) (144, 45, 20) 129 12 129 12 true = true := by decide +kernel

theorem cover_win3 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (144, 45, 20)) : CoverAt win3 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 144 ∧ S.2.1 + H.2.1 ≤ 45 ∧ S.2.2 + H.2.2 ≤ 20 := hc
  by_cases hsplit0 : S.1 ≤ 129
  · by_cases hsplit0 : S.2.1 ≤ 28
    · by_cases hsplit0 : S.2.2 ≤ 12
      · by_cases hsplit0 : S.2.2 ≤ 6
        · by_cases hsplit0 : S.1 ≤ 64
          · exact ⟨(64, 28, 6), (144, 45, 20),
              ⟨by change S.1 ≤ 64; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 6; omega⟩,
              ⟨by change H.1 ≤ 144; omega, by change H.2.1 ≤ 45; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_3_0⟩
          · exact ⟨(129, 28, 6), (79, 45, 20),
              ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 6; omega⟩,
              ⟨by change H.1 ≤ 79; omega, by change H.2.1 ≤ 45; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_3_1⟩
        · by_cases hsplit2 : S.1 ≤ 96
          · exact ⟨(96, 28, 12), (137, 38, 13),
              ⟨by change S.1 ≤ 96; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 12; omega⟩,
              ⟨by change H.1 ≤ 137; omega, by change H.2.1 ≤ 38; omega, by change H.2.2 ≤ 13; omega⟩, Or.inl box_3_2⟩
          · by_cases hsplit3 : S.1 ≤ 119
            · by_cases hsplit3 : S.1 ≤ 118
              · by_cases hsplit3 : S.2.1 ≤ 25
                · exact ⟨(118, 25, 12), (47, 38, 13),
                    ⟨by change S.1 ≤ 118; omega, by change S.2.1 ≤ 25; omega, by change S.2.2 ≤ 12; omega⟩,
                    ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 38; omega, by change H.2.2 ≤ 13; omega⟩, Or.inl box_3_3⟩
                · by_cases hsplit4 : S.1 ≤ 107
                  · exact ⟨(107, 28, 12), (47, 19, 13),
                      ⟨by change S.1 ≤ 107; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 12; omega⟩,
                      ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 13; omega⟩, Or.inl box_3_4⟩
                  · exact ⟨(118, 28, 12), (36, 19, 13),
                      ⟨by change S.1 ≤ 118; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 12; omega⟩,
                      ⟨by change H.1 ≤ 36; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 13; omega⟩, Or.inr box_3_5⟩
              · by_cases hsplit6 : S.2.2 ≤ 9
                · exact ⟨(119, 28, 9), (25, 25, 13),
                    ⟨by change S.1 ≤ 119; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 9; omega⟩,
                    ⟨by change H.1 ≤ 25; omega, by change H.2.1 ≤ 25; omega, by change H.2.2 ≤ 13; omega⟩, Or.inr box_3_6⟩
                · exact ⟨(119, 28, 12), (25, 25, 10),
                    ⟨by change S.1 ≤ 119; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 12; omega⟩,
                    ⟨by change H.1 ≤ 25; omega, by change H.2.1 ≤ 25; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_3_7⟩
            · exact ⟨(129, 28, 12), (24, 24, 13),
                ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 12; omega⟩,
                ⟨by change H.1 ≤ 24; omega, by change H.2.1 ≤ 24; omega, by change H.2.2 ≤ 13; omega⟩, Or.inr box_3_8⟩
      · by_cases hsplit9 : S.1 ≤ 114
        · by_cases hsplit9 : S.1 ≤ 80
          · exact ⟨(80, 28, 20), (131, 32, 7),
              ⟨by change S.1 ≤ 80; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 131; omega, by change H.2.1 ≤ 32; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_3_9⟩
          · by_cases hsplit10 : S.2.1 ≤ 26
            · by_cases hsplit10 : S.2.2 ≤ 18
              · by_cases hsplit10 : S.1 ≤ 112
                · by_cases hsplit10 : S.2.1 ≤ 22
                  · exact ⟨(112, 22, 18), (63, 32, 7),
                      ⟨by change S.1 ≤ 112; omega, by change S.2.1 ≤ 22; omega, by change S.2.2 ≤ 18; omega⟩,
                      ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 32; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_3_10⟩
                  · by_cases hsplit11 : S.1 ≤ 95
                    · exact ⟨(95, 26, 18), (63, 22, 7),
                        ⟨by change S.1 ≤ 95; omega, by change S.2.1 ≤ 26; omega, by change S.2.2 ≤ 18; omega⟩,
                        ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_3_11⟩
                    · exact ⟨(112, 26, 18), (48, 22, 7),
                        ⟨by change S.1 ≤ 112; omega, by change S.2.1 ≤ 26; omega, by change S.2.2 ≤ 18; omega⟩,
                        ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_12⟩
                · by_cases hsplit13 : S.2.1 ≤ 19
                  · exact ⟨(114, 19, 18), (31, 31, 7),
                      ⟨by change S.1 ≤ 114; omega, by change S.2.1 ≤ 19; omega, by change S.2.2 ≤ 18; omega⟩,
                      ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 31; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_13⟩
                  · exact ⟨(114, 26, 18), (31, 25, 7),
                      ⟨by change S.1 ≤ 114; omega, by change S.2.1 ≤ 26; omega, by change S.2.2 ≤ 18; omega⟩,
                      ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 25; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_14⟩
              · by_cases hsplit15 : S.1 ≤ 97
                · exact ⟨(97, 26, 20), (63, 26, 1),
                    ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 26; omega, by change S.2.2 ≤ 20; omega⟩,
                    ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 26; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_3_15⟩
                · exact ⟨(114, 26, 20), (46, 26, 1),
                    ⟨by change S.1 ≤ 114; omega, by change S.2.1 ≤ 26; omega, by change S.2.2 ≤ 20; omega⟩,
                    ⟨by change H.1 ≤ 46; omega, by change H.2.1 ≤ 26; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_3_16⟩
            · by_cases hsplit17 : S.1 ≤ 96
              · exact ⟨(96, 28, 20), (63, 18, 7),
                  ⟨by change S.1 ≤ 96; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_17⟩
              · exact ⟨(114, 28, 20), (47, 18, 7),
                  ⟨by change S.1 ≤ 114; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_18⟩
        · exact ⟨(129, 28, 20), (29, 29, 7),
            ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 28; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 29; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_19⟩
    · by_cases hsplit20 : S.1 ≤ 113
      · by_cases hsplit20 : S.2.1 ≤ 41
        · by_cases hsplit20 : S.1 ≤ 108
          · by_cases hsplit20 : S.1 ≤ 63
            · exact ⟨(63, 41, 20), (115, 16, 16),
                ⟨by change S.1 ≤ 63; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 20; omega⟩,
                ⟨by change H.1 ≤ 115; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 16; omega⟩, Or.inl box_3_20⟩
            · by_cases hsplit21 : S.2.1 ≤ 36
              · by_cases hsplit21 : S.2.2 ≤ 17
                · by_cases hsplit21 : S.2.2 ≤ 16
                  · by_cases hsplit21 : S.2.2 ≤ 8
                    · exact ⟨(108, 36, 8), (80, 16, 16),
                        ⟨by change S.1 ≤ 108; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 8; omega⟩,
                        ⟨by change H.1 ≤ 80; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 16; omega⟩, Or.inl box_3_21⟩
                    · by_cases hsplit22 : S.1 ≤ 91
                      · by_cases hsplit22 : S.1 ≤ 88
                        · by_cases hsplit22 : S.1 ≤ 75
                          · exact ⟨(75, 36, 16), (80, 16, 11),
                              ⟨by change S.1 ≤ 75; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 16; omega⟩,
                              ⟨by change H.1 ≤ 80; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_3_22⟩
                          · by_cases hsplit23 : S.2.2 ≤ 13
                            · by_cases hsplit23 : S.2.2 ≤ 12
                              · by_cases hsplit23 : S.2.1 ≤ 34
                                · exact ⟨(88, 34, 12), (68, 16, 11),
                                    ⟨by change S.1 ≤ 88; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 12; omega⟩,
                                    ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_3_23⟩
                                · exact ⟨(88, 36, 12), (68, 10, 10),
                                    ⟨by change S.1 ≤ 88; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 12; omega⟩,
                                    ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_3_24⟩
                              · exact ⟨(88, 36, 13), (68, 16, 7),
                                  ⟨by change S.1 ≤ 88; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 13; omega⟩,
                                  ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_25⟩
                            · exact ⟨(88, 36, 16), (68, 16, 6),
                                ⟨by change S.1 ≤ 88; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 16; omega⟩,
                                ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_3_26⟩
                        · by_cases hsplit27 : S.2.2 ≤ 12
                          · exact ⟨(91, 36, 12), (55, 16, 11),
                              ⟨by change S.1 ≤ 91; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 12; omega⟩,
                              ⟨by change H.1 ≤ 55; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_3_27⟩
                          · exact ⟨(91, 36, 16), (55, 16, 7),
                              ⟨by change S.1 ≤ 91; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 16; omega⟩,
                              ⟨by change H.1 ≤ 55; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_28⟩
                      · by_cases hsplit29 : S.2.2 ≤ 12
                        · exact ⟨(108, 36, 12), (52, 16, 11),
                            ⟨by change S.1 ≤ 108; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 12; omega⟩,
                            ⟨by change H.1 ≤ 52; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_3_29⟩
                        · exact ⟨(108, 36, 16), (52, 16, 7),
                            ⟨by change S.1 ≤ 108; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 16; omega⟩,
                            ⟨by change H.1 ≤ 52; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_3_30⟩
                  · by_cases hsplit31 : S.1 ≤ 80
                    · exact ⟨(80, 36, 17), (80, 16, 3),
                        ⟨by change S.1 ≤ 80; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 17; omega⟩,
                        ⟨by change H.1 ≤ 80; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_3_31⟩
                    · exact ⟨(108, 36, 17), (63, 16, 3),
                        ⟨by change S.1 ≤ 108; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 17; omega⟩,
                        ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_3_32⟩
                · by_cases hsplit33 : S.1 ≤ 85
                  · exact ⟨(85, 36, 20), (80, 16, 2),
                      ⟨by change S.1 ≤ 85; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 20; omega⟩,
                      ⟨by change H.1 ≤ 80; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_3_33⟩
                  · exact ⟨(108, 36, 20), (58, 16, 2),
                      ⟨by change S.1 ≤ 108; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 20; omega⟩,
                      ⟨by change H.1 ≤ 58; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 2; omega⟩, Or.inr box_3_34⟩
              · by_cases hsplit35 : S.1 ≤ 77
                · exact ⟨(77, 41, 20), (80, 8, 8),
                    ⟨by change S.1 ≤ 77; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 20; omega⟩,
                    ⟨by change H.1 ≤ 80; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_3_35⟩
                · exact ⟨(108, 41, 20), (66, 8, 8),
                    ⟨by change S.1 ≤ 108; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 20; omega⟩,
                    ⟨by change H.1 ≤ 66; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_3_36⟩
          · by_cases hsplit37 : S.2.2 ≤ 8
            · exact ⟨(113, 41, 8), (35, 16, 16),
                ⟨by change S.1 ≤ 113; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 8; omega⟩,
                ⟨by change H.1 ≤ 35; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 16; omega⟩, Or.inr box_3_37⟩
            · exact ⟨(113, 41, 20), (35, 16, 11),
                ⟨by change S.1 ≤ 113; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 20; omega⟩,
                ⟨by change H.1 ≤ 35; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_3_38⟩
        · by_cases hsplit39 : S.1 ≤ 77
          · exact ⟨(77, 45, 20), (102, 3, 3),
              ⟨by change S.1 ≤ 77; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 102; omega, by change H.2.1 ≤ 3; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_3_39⟩
          · exact ⟨(113, 45, 20), (66, 3, 3),
              ⟨by change S.1 ≤ 113; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 66; omega, by change H.2.1 ≤ 3; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_3_40⟩
      · by_cases hsplit41 : S.2.2 ≤ 8
        · exact ⟨(129, 45, 8), (30, 16, 16),
            ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 8; omega⟩,
            ⟨by change H.1 ≤ 30; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 16; omega⟩, Or.inr box_3_41⟩
        · by_cases hsplit42 : S.1 ≤ 121
          · exact ⟨(121, 45, 20), (30, 16, 11),
              ⟨by change S.1 ≤ 121; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 30; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_3_42⟩
          · exact ⟨(129, 45, 20), (22, 16, 11),
              ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 22; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_3_43⟩
  · exact ⟨(144, 45, 20), (14, 14, 14),
      ⟨by change S.1 ≤ 144; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
      ⟨by change H.1 ≤ 14; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 14; omega⟩, Or.inr box_3_44⟩

end

end Koala7000.MiddleWindow7000
