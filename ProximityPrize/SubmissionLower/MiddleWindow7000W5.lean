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

private theorem box_5_0 : boxCertOK win5 (52, 15, 6) (147, 45, 20) (52, 15, 6) (147, 15, 7) 75 1 139 13 false = true := by decide +kernel
private theorem box_5_1 : boxCertOK win5 (52, 15, 6) (131, 29, 20) (52, 15, 6) (147, 32, 7) 75 1 139 13 false = true := by decide +kernel
private theorem box_5_2 : boxCertOK win5 (52, 15, 6) (139, 37, 12) (52, 15, 6) (61, 32, 12) 75 1 139 13 false = true := by decide +kernel
private theorem box_5_3 : boxCertOK win5 (52, 15, 6) (85, 37, 12) (52, 15, 6) (115, 32, 12) 75 1 139 13 false = true := by decide +kernel
private theorem box_5_4 : boxCertOK win5 (52, 15, 6) (31, 31, 12) (52, 15, 6) (131, 32, 12) 75 1 139 13 false = true := by decide +kernel
private theorem box_5_5 : boxCertOK win5 (15, 15, 12) (15, 15, 12) (147, 32, 12) (147, 32, 12) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_6 : boxCertOK win5 (52, 15, 6) (134, 32, 7) (52, 15, 6) (92, 32, 20) 75 1 139 13 false = true := by decide +kernel
private theorem box_5_7 : boxCertOK win5 (52, 15, 6) (54, 32, 7) (52, 15, 6) (126, 27, 20) 75 1 139 13 false = true := by decide +kernel
private theorem box_5_8 : boxCertOK win5 (52, 15, 6) (54, 17, 7) (52, 15, 6) (111, 32, 18) 75 1 139 13 false = true := by decide +kernel
private theorem box_5_9 : boxCertOK win5 (35, 17, 7) (35, 17, 7) (114, 32, 18) (114, 32, 18) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_10 : boxCertOK win5 (54, 17, 1) (54, 17, 1) (114, 32, 20) (114, 32, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_11 : boxCertOK win5 (32, 17, 7) (32, 17, 7) (120, 32, 20) (120, 32, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_12 : boxCertOK win5 (26, 17, 7) (26, 17, 7) (126, 32, 20) (126, 32, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_13 : boxCertOK win5 (20, 20, 7) (20, 20, 7) (147, 32, 16) (147, 32, 16) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_14 : boxCertOK win5 (20, 20, 3) (20, 20, 3) (147, 32, 20) (147, 32, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_15 : boxCertOK win5 (52, 15, 6) (114, 12, 12) (52, 15, 6) (79, 45, 20) 75 1 139 13 false = true := by decide +kernel
private theorem box_5_16 : boxCertOK win5 (52, 15, 6) (67, 12, 12) (52, 15, 6) (120, 39, 11) 75 1 139 13 false = true := by decide +kernel
private theorem box_5_17 : boxCertOK win5 (52, 15, 6) (67, 12, 8) (52, 15, 6) (103, 39, 15) 75 1 139 13 false = true := by decide +kernel
private theorem box_5_18 : boxCertOK win5 (52, 15, 6) (67, 12, 4) (52, 15, 6) (91, 39, 19) 75 1 139 13 false = true := by decide +kernel
private theorem box_5_19 : boxCertOK win5 (55, 12, 4) (55, 12, 4) (103, 39, 19) (103, 39, 19) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_20 : boxCertOK win5 (43, 12, 8) (43, 12, 8) (104, 39, 15) (104, 39, 15) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_21 : boxCertOK win5 (43, 12, 4) (43, 12, 4) (104, 39, 19) (104, 39, 19) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_22 : boxCertOK win5 (42, 12, 8) (42, 12, 8) (107, 39, 15) (107, 39, 15) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_23 : boxCertOK win5 (42, 12, 4) (42, 12, 4) (107, 39, 19) (107, 39, 19) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_24 : boxCertOK win5 (39, 12, 8) (39, 12, 8) (120, 39, 15) (120, 39, 15) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_25 : boxCertOK win5 (39, 12, 4) (39, 12, 4) (120, 39, 19) (120, 39, 19) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_26 : boxCertOK win5 (67, 5, 5) (67, 5, 5) (98, 40, 19) (98, 40, 19) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_27 : boxCertOK win5 (48, 5, 5) (48, 5, 5) (120, 40, 19) (120, 40, 19) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_28 : boxCertOK win5 (67, 12, 0) (67, 12, 0) (98, 40, 20) (98, 40, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_29 : boxCertOK win5 (48, 12, 0) (48, 12, 0) (120, 40, 20) (120, 40, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_30 : boxCertOK win5 (26, 12, 12) (26, 12, 12) (125, 40, 10) (125, 40, 10) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_31 : boxCertOK win5 (26, 12, 9) (26, 12, 9) (125, 40, 20) (125, 40, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_32 : boxCertOK win5 (67, 4, 4) (67, 4, 4) (102, 45, 20) (102, 45, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_33 : boxCertOK win5 (44, 4, 4) (44, 4, 4) (125, 45, 20) (125, 45, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_34 : boxCertOK win5 (21, 12, 12) (21, 12, 12) (136, 45, 11) (136, 45, 11) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_35 : boxCertOK win5 (10, 10, 10) (10, 10, 10) (147, 45, 11) (147, 45, 11) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_36 : boxCertOK win5 (21, 12, 8) (21, 12, 8) (136, 45, 20) (136, 45, 20) 139 13 139 13 true = true := by decide +kernel
private theorem box_5_37 : boxCertOK win5 (10, 10, 8) (10, 10, 8) (147, 45, 20) (147, 45, 20) 139 13 139 13 true = true := by decide +kernel

theorem cover_win5 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (147, 45, 20)) : CoverAt win5 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 147 ∧ S.2.1 + H.2.1 ≤ 45 ∧ S.2.2 + H.2.2 ≤ 20 := hc
  by_cases hsplit0 : S.2.1 ≤ 32
  · by_cases hsplit0 : S.2.2 ≤ 12
    · by_cases hsplit0 : S.2.2 ≤ 7
      · by_cases hsplit0 : S.2.1 ≤ 15
        · exact ⟨(147, 15, 7), (147, 45, 20),
            ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 15; omega, by change S.2.2 ≤ 7; omega⟩,
            ⟨by change H.1 ≤ 147; omega, by change H.2.1 ≤ 45; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_5_0⟩
        · exact ⟨(147, 32, 7), (131, 29, 20),
            ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 7; omega⟩,
            ⟨by change H.1 ≤ 131; omega, by change H.2.1 ≤ 29; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_5_1⟩
      · by_cases hsplit2 : S.1 ≤ 115
        · by_cases hsplit2 : S.1 ≤ 61
          · exact ⟨(61, 32, 12), (139, 37, 12),
              ⟨by change S.1 ≤ 61; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 12; omega⟩,
              ⟨by change H.1 ≤ 139; omega, by change H.2.1 ≤ 37; omega, by change H.2.2 ≤ 12; omega⟩, Or.inl box_5_2⟩
          · exact ⟨(115, 32, 12), (85, 37, 12),
              ⟨by change S.1 ≤ 115; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 12; omega⟩,
              ⟨by change H.1 ≤ 85; omega, by change H.2.1 ≤ 37; omega, by change H.2.2 ≤ 12; omega⟩, Or.inl box_5_3⟩
        · by_cases hsplit4 : S.1 ≤ 131
          · exact ⟨(131, 32, 12), (31, 31, 12),
              ⟨by change S.1 ≤ 131; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 12; omega⟩,
              ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 31; omega, by change H.2.2 ≤ 12; omega⟩, Or.inl box_5_4⟩
          · exact ⟨(147, 32, 12), (15, 15, 12),
              ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 12; omega⟩,
              ⟨by change H.1 ≤ 15; omega, by change H.2.1 ≤ 15; omega, by change H.2.2 ≤ 12; omega⟩, Or.inr box_5_5⟩
    · by_cases hsplit6 : S.1 ≤ 126
      · by_cases hsplit6 : S.1 ≤ 92
        · exact ⟨(92, 32, 20), (134, 32, 7),
            ⟨by change S.1 ≤ 92; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 134; omega, by change H.2.1 ≤ 32; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_5_6⟩
        · by_cases hsplit7 : S.2.1 ≤ 27
          · exact ⟨(126, 27, 20), (54, 32, 7),
              ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 27; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 32; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_5_7⟩
          · by_cases hsplit8 : S.1 ≤ 114
            · by_cases hsplit8 : S.2.2 ≤ 18
              · by_cases hsplit8 : S.1 ≤ 111
                · exact ⟨(111, 32, 18), (54, 17, 7),
                    ⟨by change S.1 ≤ 111; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 18; omega⟩,
                    ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 7; omega⟩, Or.inl box_5_8⟩
                · exact ⟨(114, 32, 18), (35, 17, 7),
                    ⟨by change S.1 ≤ 114; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 18; omega⟩,
                    ⟨by change H.1 ≤ 35; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_5_9⟩
              · exact ⟨(114, 32, 20), (54, 17, 1),
                  ⟨by change S.1 ≤ 114; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 54; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 1; omega⟩, Or.inr box_5_10⟩
            · by_cases hsplit11 : S.1 ≤ 120
              · exact ⟨(120, 32, 20), (32, 17, 7),
                  ⟨by change S.1 ≤ 120; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 32; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_5_11⟩
              · exact ⟨(126, 32, 20), (26, 17, 7),
                  ⟨by change S.1 ≤ 126; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 17; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_5_12⟩
      · by_cases hsplit13 : S.2.2 ≤ 16
        · exact ⟨(147, 32, 16), (20, 20, 7),
            ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 16; omega⟩,
            ⟨by change H.1 ≤ 20; omega, by change H.2.1 ≤ 20; omega, by change H.2.2 ≤ 7; omega⟩, Or.inr box_5_13⟩
        · exact ⟨(147, 32, 20), (20, 20, 3),
            ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 32; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 20; omega, by change H.2.1 ≤ 20; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_5_14⟩
  · by_cases hsplit15 : S.1 ≤ 125
    · by_cases hsplit15 : S.1 ≤ 79
      · exact ⟨(79, 45, 20), (114, 12, 12),
          ⟨by change S.1 ≤ 79; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
          ⟨by change H.1 ≤ 114; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inl box_5_15⟩
      · by_cases hsplit16 : S.2.1 ≤ 40
        · by_cases hsplit16 : S.1 ≤ 120
          · by_cases hsplit16 : S.2.2 ≤ 19
            · by_cases hsplit16 : S.2.1 ≤ 39
              · by_cases hsplit16 : S.2.2 ≤ 11
                · exact ⟨(120, 39, 11), (67, 12, 12),
                    ⟨by change S.1 ≤ 120; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 11; omega⟩,
                    ⟨by change H.1 ≤ 67; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inl box_5_16⟩
                · by_cases hsplit17 : S.1 ≤ 107
                  · by_cases hsplit17 : S.1 ≤ 104
                    · by_cases hsplit17 : S.1 ≤ 103
                      · by_cases hsplit17 : S.2.2 ≤ 15
                        · exact ⟨(103, 39, 15), (67, 12, 8),
                            ⟨by change S.1 ≤ 103; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 15; omega⟩,
                            ⟨by change H.1 ≤ 67; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_5_17⟩
                        · by_cases hsplit18 : S.1 ≤ 91
                          · exact ⟨(91, 39, 19), (67, 12, 4),
                              ⟨by change S.1 ≤ 91; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 19; omega⟩,
                              ⟨by change H.1 ≤ 67; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 4; omega⟩, Or.inl box_5_18⟩
                          · exact ⟨(103, 39, 19), (55, 12, 4),
                              ⟨by change S.1 ≤ 103; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 19; omega⟩,
                              ⟨by change H.1 ≤ 55; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_5_19⟩
                      · by_cases hsplit20 : S.2.2 ≤ 15
                        · exact ⟨(104, 39, 15), (43, 12, 8),
                            ⟨by change S.1 ≤ 104; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 15; omega⟩,
                            ⟨by change H.1 ≤ 43; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_5_20⟩
                        · exact ⟨(104, 39, 19), (43, 12, 4),
                            ⟨by change S.1 ≤ 104; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 19; omega⟩,
                            ⟨by change H.1 ≤ 43; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_5_21⟩
                    · by_cases hsplit22 : S.2.2 ≤ 15
                      · exact ⟨(107, 39, 15), (42, 12, 8),
                          ⟨by change S.1 ≤ 107; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 15; omega⟩,
                          ⟨by change H.1 ≤ 42; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_5_22⟩
                      · exact ⟨(107, 39, 19), (42, 12, 4),
                          ⟨by change S.1 ≤ 107; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 19; omega⟩,
                          ⟨by change H.1 ≤ 42; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_5_23⟩
                  · by_cases hsplit24 : S.2.2 ≤ 15
                    · exact ⟨(120, 39, 15), (39, 12, 8),
                        ⟨by change S.1 ≤ 120; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 15; omega⟩,
                        ⟨by change H.1 ≤ 39; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_5_24⟩
                    · exact ⟨(120, 39, 19), (39, 12, 4),
                        ⟨by change S.1 ≤ 120; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 19; omega⟩,
                        ⟨by change H.1 ≤ 39; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_5_25⟩
              · by_cases hsplit26 : S.1 ≤ 98
                · exact ⟨(98, 40, 19), (67, 5, 5),
                    ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 19; omega⟩,
                    ⟨by change H.1 ≤ 67; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_5_26⟩
                · exact ⟨(120, 40, 19), (48, 5, 5),
                    ⟨by change S.1 ≤ 120; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 19; omega⟩,
                    ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 5; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_5_27⟩
            · by_cases hsplit28 : S.1 ≤ 98
              · exact ⟨(98, 40, 20), (67, 12, 0),
                  ⟨by change S.1 ≤ 98; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 67; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_5_28⟩
              · exact ⟨(120, 40, 20), (48, 12, 0),
                  ⟨by change S.1 ≤ 120; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 20; omega⟩,
                  ⟨by change H.1 ≤ 48; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 0; omega⟩, Or.inr box_5_29⟩
          · by_cases hsplit30 : S.2.2 ≤ 10
            · exact ⟨(125, 40, 10), (26, 12, 12),
                ⟨by change S.1 ≤ 125; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 10; omega⟩,
                ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inr box_5_30⟩
            · exact ⟨(125, 40, 20), (26, 12, 9),
                ⟨by change S.1 ≤ 125; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 20; omega⟩,
                ⟨by change H.1 ≤ 26; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_5_31⟩
        · by_cases hsplit32 : S.1 ≤ 102
          · exact ⟨(102, 45, 20), (67, 4, 4),
              ⟨by change S.1 ≤ 102; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 67; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_5_32⟩
          · exact ⟨(125, 45, 20), (44, 4, 4),
              ⟨by change S.1 ≤ 125; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_5_33⟩
    · by_cases hsplit34 : S.2.2 ≤ 11
      · by_cases hsplit34 : S.1 ≤ 136
        · exact ⟨(136, 45, 11), (21, 12, 12),
            ⟨by change S.1 ≤ 136; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 11; omega⟩,
            ⟨by change H.1 ≤ 21; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 12; omega⟩, Or.inr box_5_34⟩
        · exact ⟨(147, 45, 11), (10, 10, 10),
            ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 11; omega⟩,
            ⟨by change H.1 ≤ 10; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_5_35⟩
      · by_cases hsplit36 : S.1 ≤ 136
        · exact ⟨(136, 45, 20), (21, 12, 8),
            ⟨by change S.1 ≤ 136; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 21; omega, by change H.2.1 ≤ 12; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_5_36⟩
        · exact ⟨(147, 45, 20), (10, 10, 8),
            ⟨by change S.1 ≤ 147; omega, by change S.2.1 ≤ 45; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 10; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_5_37⟩

end

end Koala7000.MiddleWindow7000
