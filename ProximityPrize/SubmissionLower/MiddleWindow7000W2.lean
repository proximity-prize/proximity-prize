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

private theorem box_2_0 : boxCertOK win2 (64, 19, 8) (138, 43, 20) (64, 19, 8) (122, 21, 4) 79 1 139 13 false = true := by decide +kernel
private theorem box_2_1 : boxCertOK win2 (64, 19, 8) (116, 21, 20) (64, 19, 8) (122, 43, 4) 79 1 139 13 false = true := by decide +kernel
private theorem box_2_2 : boxCertOK win2 (64, 19, 8) (133, 38, 15) (64, 19, 8) (61, 21, 20) 79 1 139 13 false = true := by decide +kernel
private theorem box_2_3 : boxCertOK win2 (64, 19, 8) (116, 21, 15) (64, 19, 8) (61, 38, 20) 79 1 139 13 false = true := by decide +kernel
private theorem box_2_4 : boxCertOK win2 (64, 19, 8) (76, 38, 15) (64, 19, 8) (118, 20, 20) 79 1 139 13 false = true := by decide +kernel
private theorem box_2_5 : boxCertOK win2 (64, 19, 8) (76, 22, 15) (64, 19, 8) (113, 33, 8) 79 1 139 13 false = true := by decide +kernel
private theorem box_2_6 : boxCertOK win2 (64, 19, 8) (76, 22, 11) (64, 19, 8) (70, 33, 19) 79 1 139 13 false = true := by decide +kernel
private theorem box_2_7 : boxCertOK win2 (64, 19, 8) (67, 22, 11) (64, 19, 8) (97, 25, 16) 79 1 139 13 false = true := by decide +kernel
private theorem box_2_8 : boxCertOK win2 (64, 19, 8) (67, 17, 11) (64, 19, 8) (85, 31, 12) 79 1 139 13 false = true := by decide +kernel
private theorem box_2_9 : boxCertOK win2 (67, 17, 7) (67, 17, 7) (85, 31, 16) (85, 31, 16) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_10 : boxCertOK win2 (52, 17, 11) (52, 17, 11) (91, 31, 16) (91, 31, 16) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_11 : boxCertOK win2 (46, 17, 11) (46, 17, 11) (97, 31, 16) (97, 31, 16) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_12 : boxCertOK win2 (67, 11, 11) (67, 11, 11) (81, 33, 16) (81, 33, 16) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_13 : boxCertOK win2 (56, 11, 11) (56, 11, 11) (97, 33, 16) (97, 33, 16) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_14 : boxCertOK win2 (67, 22, 3) (67, 22, 3) (97, 26, 19) (97, 26, 19) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_15 : boxCertOK win2 (67, 16, 3) (67, 16, 3) (97, 33, 19) (97, 33, 19) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_16 : boxCertOK win2 (76, 22, 0) (76, 22, 0) (79, 33, 20) (79, 33, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_17 : boxCertOK win2 (58, 22, 0) (58, 22, 0) (97, 33, 20) (97, 33, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_18 : boxCertOK win2 (40, 22, 11) (40, 22, 11) (100, 24, 20) (100, 24, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_19 : boxCertOK win2 (40, 18, 11) (40, 18, 11) (100, 33, 20) (100, 33, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_20 : boxCertOK win2 (37, 22, 11) (37, 22, 11) (113, 25, 20) (113, 25, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_21 : boxCertOK win2 (37, 17, 11) (37, 17, 11) (113, 33, 20) (113, 33, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_22 : boxCertOK win2 (76, 9, 9) (76, 9, 9) (79, 34, 20) (79, 34, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_23 : boxCertOK win2 (58, 9, 9) (58, 9, 9) (113, 34, 20) (113, 34, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_24 : boxCertOK win2 (24, 22, 15) (24, 22, 15) (118, 34, 8) (118, 34, 8) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_25 : boxCertOK win2 (24, 22, 11) (24, 22, 11) (118, 34, 20) (118, 34, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_26 : boxCertOK win2 (19, 19, 15) (19, 19, 15) (119, 34, 20) (119, 34, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_27 : boxCertOK win2 (76, 8, 8) (76, 8, 8) (90, 38, 20) (90, 38, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_28 : boxCertOK win2 (47, 8, 8) (47, 8, 8) (119, 38, 20) (119, 38, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_29 : boxCertOK win2 (18, 18, 15) (18, 18, 15) (122, 38, 12) (122, 38, 12) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_30 : boxCertOK win2 (18, 18, 7) (18, 18, 7) (122, 38, 20) (122, 38, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_31 : boxCertOK win2 (99, 4, 4) (99, 4, 4) (80, 43, 20) (80, 43, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_32 : boxCertOK win2 (57, 4, 4) (57, 4, 4) (122, 43, 20) (122, 43, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_33 : boxCertOK win2 (15, 15, 15) (15, 15, 15) (130, 43, 20) (130, 43, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_2_34 : boxCertOK win2 (7, 7, 7) (7, 7, 7) (138, 43, 20) (138, 43, 20) 139 13 139 13 true = true := by decide +kernel

theorem cover_win2 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (138, 43, 20)) : CoverAt win2 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 138 ∧ S.2.1 + H.2.1 ≤ 43 ∧ S.2.2 + H.2.2 ≤ 20 := hc
  by_cases hsplit0 : S.1 ≤ 122
  · by_cases hsplit0 : S.2.2 ≤ 4
    · by_cases hsplit0 : S.2.1 ≤ 21
      · exact ⟨(122, 21, 4), (138, 43, 20),
          ⟨by change S.1 ≤ 122; omega, by change S.2.1 ≤ 21; omega, by change S.2.2 ≤ 4; omega⟩,
          ⟨by change H.1 ≤ 138; omega, by change H.2.1 ≤ 43; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_2_0⟩
      · exact ⟨(122, 43, 4), (116, 21, 20),
          ⟨by change S.1 ≤ 122; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 4; omega⟩,
          ⟨by change H.1 ≤ 116; omega, by change H.2.1 ≤ 21; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_2_1⟩
    · by_cases hsplit2 : S.2.1 ≤ 38
      · by_cases hsplit2 : S.1 ≤ 119
        · by_cases hsplit2 : S.1 ≤ 61
          · by_cases hsplit2 : S.2.1 ≤ 21
            · exact ⟨(61, 21, 20), (133, 38, 15),
                ⟨by change S.1 ≤ 61; omega, by change S.2.1 ≤ 21; omega, by change S.2.2 ≤ 20; omega⟩,
                ⟨by change H.1 ≤ 133; omega, by change H.2.1 ≤ 38; omega, by change H.2.2 ≤ 15; omega⟩, Or.inl box_2_2⟩
            · exact ⟨(61, 38, 20), (116, 21, 15),
                ⟨by change S.1 ≤ 61; omega, by change S.2.1 ≤ 38; omega, by change S.2.2 ≤ 20; omega⟩,
                ⟨by change H.1 ≤ 116; omega, by change H.2.1 ≤ 21; omega, by change H.2.2 ≤ 15; omega⟩, Or.inl box_2_3⟩
          · by_cases hsplit4 : S.2.1 ≤ 34
            · by_cases hsplit4 : S.1 ≤ 118
              · by_cases hsplit4 : S.2.1 ≤ 20
                · exact ⟨(118, 20, 20), (76, 38, 15),
                    ⟨by change S.1 ≤ 118; omega, by change S.2.1 ≤ 20; omega, by change S.2.2 ≤ 20; omega⟩,
                    ⟨by change H.1 ≤ 76; omega, by change H.2.1 ≤ 38; omega, by change H.2.2 ≤ 15; omega⟩, Or.inl box_2_4⟩
                · by_cases hsplit5 : S.1 ≤ 113
                  · by_cases hsplit5 : S.2.1 ≤ 33
                    · by_cases hsplit5 : S.2.2 ≤ 8
                      · exact ⟨(113, 33, 8), (76, 22, 15),
                          ⟨by change S.1 ≤ 113; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 8; omega⟩,
                          ⟨by change H.1 ≤ 76; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 15; omega⟩, Or.inl box_2_5⟩
                      · by_cases hsplit6 : S.1 ≤ 100
                        · by_cases hsplit6 : S.1 ≤ 97
                          · by_cases hsplit6 : S.2.2 ≤ 19
                            · by_cases hsplit6 : S.1 ≤ 70
                              · exact ⟨(70, 33, 19), (76, 22, 11),
                                  ⟨by change S.1 ≤ 70; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 19; omega⟩,
                                  ⟨by change H.1 ≤ 76; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_2_6⟩
                              · by_cases hsplit7 : S.2.2 ≤ 16
                                · by_cases hsplit7 : S.2.1 ≤ 31
                                  · by_cases hsplit7 : S.2.1 ≤ 25
                                    · exact ⟨(97, 25, 16), (67, 22, 11),
                                        ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 25; omega, by change S.2.2 ≤ 16; omega⟩,
                                        ⟨by change H.1 ≤ 67; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_2_7⟩
                                    · by_cases hsplit8 : S.1 ≤ 85
                                      · by_cases hsplit8 : S.2.2 ≤ 12
                                        · exact ⟨(85, 31, 12), (67, 17, 11),
                                            ⟨by change S.1 ≤ 85; omega, by change S.2.1 ≤ 31; omega, by change S.2.2 ≤ 12; omega⟩,
                                            ⟨by change H.1 ≤ 67; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 11; omega⟩, Or.inl box_2_8⟩
                                        · exact ⟨(85, 31, 16), (67, 17, 7),
                                            ⟨by change S.1 ≤ 85; omega, by change S.2.1 ≤ 31; omega, by change S.2.2 ≤ 16; omega⟩,
                                            ⟨by change H.1 ≤ 67; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_2_9⟩
                                      · by_cases hsplit10 : S.1 ≤ 91
                                        · exact ⟨(91, 31, 16), (52, 17, 11),
                                            ⟨by change S.1 ≤ 91; omega, by change S.2.1 ≤ 31; omega, by change S.2.2 ≤ 16; omega⟩,
                                            ⟨by change H.1 ≤ 52; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_2_10⟩
                                        · exact ⟨(97, 31, 16), (46, 17, 11),
                                            ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 31; omega, by change S.2.2 ≤ 16; omega⟩,
                                            ⟨by change H.1 ≤ 46; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_2_11⟩
                                  · by_cases hsplit12 : S.1 ≤ 81
                                    · exact ⟨(81, 33, 16), (67, 11, 11),
                                        ⟨by change S.1 ≤ 81; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 16; omega⟩,
                                        ⟨by change H.1 ≤ 67; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_2_12⟩
                                    · exact ⟨(97, 33, 16), (56, 11, 11),
                                        ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 16; omega⟩,
                                        ⟨by change H.1 ≤ 56; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_2_13⟩
                                · by_cases hsplit14 : S.2.1 ≤ 26
                                  · exact ⟨(97, 26, 19), (67, 22, 3),
                                      ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 26; omega, by change S.2.2 ≤ 19; omega⟩,
                                      ⟨by change H.1 ≤ 67; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_2_14⟩
                                  · exact ⟨(97, 33, 19), (67, 16, 3),
                                      ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 19; omega⟩,
                                      ⟨by change H.1 ≤ 67; omega, by change H.2.1 ≤ 16; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_2_15⟩
                            · by_cases hsplit16 : S.1 ≤ 79
                              · exact ⟨(79, 33, 20), (76, 22, 0),
                                  ⟨by change S.1 ≤ 79; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
                                  ⟨by change H.1 ≤ 76; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_2_16⟩
                              · exact ⟨(97, 33, 20), (58, 22, 0),
                                  ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
                                  ⟨by change H.1 ≤ 58; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_2_17⟩
                          · by_cases hsplit18 : S.2.1 ≤ 24
                            · exact ⟨(100, 24, 20), (40, 22, 11),
                                ⟨by change S.1 ≤ 100; omega, by change S.2.1 ≤ 24; omega, by change S.2.2 ≤ 20; omega⟩,
                                ⟨by change H.1 ≤ 40; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_2_18⟩
                            · exact ⟨(100, 33, 20), (40, 18, 11),
                                ⟨by change S.1 ≤ 100; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
                                ⟨by change H.1 ≤ 40; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_2_19⟩
                        · by_cases hsplit20 : S.2.1 ≤ 25
                          · exact ⟨(113, 25, 20), (37, 22, 11),
                              ⟨by change S.1 ≤ 113; omega, by change S.2.1 ≤ 25; omega, by change S.2.2 ≤ 20; omega⟩,
                              ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_2_20⟩
                          · exact ⟨(113, 33, 20), (37, 17, 11),
                              ⟨by change S.1 ≤ 113; omega, by change S.2.1 ≤ 33; omega, by change S.2.2 ≤ 20; omega⟩,
                              ⟨by change H.1 ≤ 37; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_2_21⟩
                    · by_cases hsplit22 : S.1 ≤ 79
                      · exact ⟨(79, 34, 20), (76, 9, 9),
                          ⟨by change S.1 ≤ 79; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 20; omega⟩,
                          ⟨by change H.1 ≤ 76; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_2_22⟩
                      · exact ⟨(113, 34, 20), (58, 9, 9),
                          ⟨by change S.1 ≤ 113; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 20; omega⟩,
                          ⟨by change H.1 ≤ 58; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_2_23⟩
                  · by_cases hsplit24 : S.2.2 ≤ 8
                    · exact ⟨(118, 34, 8), (24, 22, 15),
                        ⟨by change S.1 ≤ 118; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 8; omega⟩,
                        ⟨by change H.1 ≤ 24; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 15; omega⟩, Or.inr box_2_24⟩
                    · exact ⟨(118, 34, 20), (24, 22, 11),
                        ⟨by change S.1 ≤ 118; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 20; omega⟩,
                        ⟨by change H.1 ≤ 24; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_2_25⟩
              · exact ⟨(119, 34, 20), (19, 19, 15),
                  ⟨by change S.1 ≤ 119; omega, by change S.2.1 ≤ 34; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 19; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 15; omega⟩, Or.inr box_2_26⟩
            · by_cases hsplit27 : S.1 ≤ 90
              · exact ⟨(90, 38, 20), (76, 8, 8),
                  ⟨by change S.1 ≤ 90; omega, by change S.2.1 ≤ 38; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 76; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_2_27⟩
              · exact ⟨(119, 38, 20), (47, 8, 8),
                  ⟨by change S.1 ≤ 119; omega, by change S.2.1 ≤ 38; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 8; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_2_28⟩
        · by_cases hsplit29 : S.2.2 ≤ 12
          · exact ⟨(122, 38, 12), (18, 18, 15),
              ⟨by change S.1 ≤ 122; omega, by change S.2.1 ≤ 38; omega, by change S.2.2 ≤ 12; omega⟩,
              ⟨by change H.1 ≤ 18; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 15; omega⟩, Or.inr box_2_29⟩
          · exact ⟨(122, 38, 20), (18, 18, 7),
              ⟨by change S.1 ≤ 122; omega, by change S.2.1 ≤ 38; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 18; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_2_30⟩
      · by_cases hsplit31 : S.1 ≤ 80
        · exact ⟨(80, 43, 20), (99, 4, 4),
            ⟨by change S.1 ≤ 80; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 99; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_2_31⟩
        · exact ⟨(122, 43, 20), (57, 4, 4),
            ⟨by change S.1 ≤ 122; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 57; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_2_32⟩
  · by_cases hsplit33 : S.1 ≤ 130
    · exact ⟨(130, 43, 20), (15, 15, 15),
        ⟨by change S.1 ≤ 130; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 20; omega⟩,
        ⟨by change H.1 ≤ 15; omega, by change H.2.1 ≤ 15; omega, by change H.2.2 ≤ 15; omega⟩, Or.inr box_2_33⟩
    · exact ⟨(138, 43, 20), (7, 7, 7),
        ⟨by change S.1 ≤ 138; omega, by change S.2.1 ≤ 43; omega, by change S.2.2 ≤ 20; omega⟩,
        ⟨by change H.1 ≤ 7; omega, by change H.2.1 ≤ 7; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_2_34⟩

end

end Koala7000.MiddleWindow7000
