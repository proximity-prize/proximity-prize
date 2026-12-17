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

private theorem box_1_0 : boxCertOK win1 (68, 20, 9) (154, 48, 22) (68, 20, 9) (139, 14, 13) 78 1 152 16 false = true := by decide +kernel
private theorem box_1_1 : boxCertOK win1 (68, 20, 9) (139, 33, 22) (68, 20, 9) (139, 29, 13) 78 1 152 16 false = true := by decide +kernel
private theorem box_1_2 : boxCertOK win1 (68, 20, 9) (140, 34, 8) (68, 20, 9) (124, 21, 21) 78 1 152 16 false = true := by decide +kernel
private theorem box_1_3 : boxCertOK win1 (68, 20, 9) (132, 26, 8) (68, 20, 9) (124, 29, 22) 78 1 152 16 false = true := by decide +kernel
private theorem box_1_4 : boxCertOK win1 (29, 29, 8) (29, 29, 8) (139, 29, 22) (139, 29, 22) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_5 : boxCertOK win1 (68, 20, 9) (124, 18, 18) (68, 20, 9) (85, 44, 22) 78 1 152 16 false = true := by decide +kernel
private theorem box_1_6 : boxCertOK win1 (68, 20, 9) (68, 18, 18) (68, 20, 9) (131, 36, 13) 78 1 152 16 false = true := by decide +kernel
private theorem box_1_7 : boxCertOK win1 (68, 20, 9) (68, 18, 8) (68, 20, 9) (108, 36, 15) 78 1 152 16 false = true := by decide +kernel
private theorem box_1_8 : boxCertOK win1 (45, 18, 8) (45, 18, 8) (131, 36, 15) (131, 36, 15) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_9 : boxCertOK win1 (22, 18, 18) (22, 18, 18) (133, 36, 7) (133, 36, 7) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_10 : boxCertOK win1 (22, 18, 14) (22, 18, 14) (133, 36, 15) (133, 36, 15) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_11 : boxCertOK win1 (68, 11, 11) (68, 11, 11) (109, 37, 15) (109, 37, 15) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_12 : boxCertOK win1 (44, 11, 11) (44, 11, 11) (133, 37, 15) (133, 37, 15) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_13 : boxCertOK win1 (68, 18, 6) (68, 18, 6) (109, 37, 16) (109, 37, 16) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_14 : boxCertOK win1 (44, 18, 6) (44, 18, 6) (133, 37, 16) (133, 37, 16) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_15 : boxCertOK win1 (68, 18, 5) (68, 18, 5) (109, 37, 22) (109, 37, 22) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_16 : boxCertOK win1 (44, 18, 5) (44, 18, 5) (133, 37, 22) (133, 37, 22) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_17 : boxCertOK win1 (68, 10, 10) (68, 10, 10) (104, 44, 22) (104, 44, 22) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_18 : boxCertOK win1 (49, 10, 10) (49, 10, 10) (133, 44, 22) (133, 44, 22) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_19 : boxCertOK win1 (20, 18, 18) (20, 18, 18) (139, 44, 10) (139, 44, 10) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_20 : boxCertOK win1 (20, 18, 11) (20, 18, 11) (139, 44, 22) (139, 44, 22) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_21 : boxCertOK win1 (109, 3, 3) (109, 3, 3) (91, 48, 22) (91, 48, 22) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_22 : boxCertOK win1 (62, 3, 3) (62, 3, 3) (139, 48, 22) (139, 48, 22) 152 16 152 16 true = true := by decide +kernel
private theorem box_1_23 : boxCertOK win1 (14, 14, 14) (14, 14, 14) (154, 48, 22) (154, 48, 22) 152 16 152 16 true = true := by decide +kernel

theorem cover_win1 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (154, 48, 22)) : CoverAt win1 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 154 ∧ S.2.1 + H.2.1 ≤ 48 ∧ S.2.2 + H.2.2 ≤ 22 := hc
  by_cases hsplit0 : S.1 ≤ 139
  · by_cases hsplit0 : S.2.1 ≤ 29
    · by_cases hsplit0 : S.2.2 ≤ 13
      · by_cases hsplit0 : S.2.1 ≤ 14
        · exact ⟨(139, 14, 13), (154, 48, 22),
            ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 14; omega, by change S.2.2 ≤ 13; omega⟩,
            ⟨by change H.1 ≤ 154; omega, by change H.2.1 ≤ 48; omega, by change H.2.2 ≤ 22; omega⟩, Or.inl box_1_0⟩
        · exact ⟨(139, 29, 13), (139, 33, 22),
            ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 13; omega⟩,
            ⟨by change H.1 ≤ 139; omega, by change H.2.1 ≤ 33; omega, by change H.2.2 ≤ 22; omega⟩, Or.inl box_1_1⟩
      · by_cases hsplit2 : S.1 ≤ 124
        · by_cases hsplit2 : S.2.1 ≤ 21
          · exact ⟨(124, 21, 21), (140, 34, 8),
              ⟨by change S.1 ≤ 124; omega, by change S.2.1 ≤ 21; omega, by change S.2.2 ≤ 21; omega⟩,
              ⟨by change H.1 ≤ 140; omega, by change H.2.1 ≤ 34; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_1_2⟩
          · exact ⟨(124, 29, 22), (132, 26, 8),
              ⟨by change S.1 ≤ 124; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 22; omega⟩,
              ⟨by change H.1 ≤ 132; omega, by change H.2.1 ≤ 26; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_1_3⟩
        · exact ⟨(139, 29, 22), (29, 29, 8),
            ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 22; omega⟩,
            ⟨by change H.1 ≤ 29; omega, by change H.2.1 ≤ 29; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_1_4⟩
    · by_cases hsplit5 : S.2.1 ≤ 44
      · by_cases hsplit5 : S.1 ≤ 133
        · by_cases hsplit5 : S.1 ≤ 85
          · exact ⟨(85, 44, 22), (124, 18, 18),
              ⟨by change S.1 ≤ 85; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 22; omega⟩,
              ⟨by change H.1 ≤ 124; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 18; omega⟩, Or.inl box_1_5⟩
          · by_cases hsplit6 : S.2.1 ≤ 37
            · by_cases hsplit6 : S.2.2 ≤ 16
              · by_cases hsplit6 : S.2.2 ≤ 15
                · by_cases hsplit6 : S.2.1 ≤ 36
                  · by_cases hsplit6 : S.1 ≤ 131
                    · by_cases hsplit6 : S.2.2 ≤ 13
                      · exact ⟨(131, 36, 13), (68, 18, 18),
                          ⟨by change S.1 ≤ 131; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 13; omega⟩,
                          ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 18; omega⟩, Or.inl box_1_6⟩
                      · by_cases hsplit7 : S.1 ≤ 108
                        · exact ⟨(108, 36, 15), (68, 18, 8),
                            ⟨by change S.1 ≤ 108; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 15; omega⟩,
                            ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_1_7⟩
                        · exact ⟨(131, 36, 15), (45, 18, 8),
                            ⟨by change S.1 ≤ 131; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 15; omega⟩,
                            ⟨by change H.1 ≤ 45; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_1_8⟩
                    · by_cases hsplit9 : S.2.2 ≤ 7
                      · exact ⟨(133, 36, 7), (22, 18, 18),
                          ⟨by change S.1 ≤ 133; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 7; omega⟩,
                          ⟨by change H.1 ≤ 22; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 18; omega⟩, Or.inr box_1_9⟩
                      · exact ⟨(133, 36, 15), (22, 18, 14),
                          ⟨by change S.1 ≤ 133; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 15; omega⟩,
                          ⟨by change H.1 ≤ 22; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 14; omega⟩, Or.inr box_1_10⟩
                  · by_cases hsplit11 : S.1 ≤ 109
                    · exact ⟨(109, 37, 15), (68, 11, 11),
                        ⟨by change S.1 ≤ 109; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 15; omega⟩,
                        ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_1_11⟩
                    · exact ⟨(133, 37, 15), (44, 11, 11),
                        ⟨by change S.1 ≤ 133; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 15; omega⟩,
                        ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 11; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_1_12⟩
                · by_cases hsplit13 : S.1 ≤ 109
                  · exact ⟨(109, 37, 16), (68, 18, 6),
                      ⟨by change S.1 ≤ 109; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 16; omega⟩,
                      ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_1_13⟩
                  · exact ⟨(133, 37, 16), (44, 18, 6),
                      ⟨by change S.1 ≤ 133; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 16; omega⟩,
                      ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 6; omega⟩, Or.inr box_1_14⟩
              · by_cases hsplit15 : S.1 ≤ 109
                · exact ⟨(109, 37, 22), (68, 18, 5),
                    ⟨by change S.1 ≤ 109; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 22; omega⟩,
                    ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_1_15⟩
                · exact ⟨(133, 37, 22), (44, 18, 5),
                    ⟨by change S.1 ≤ 133; omega, by change S.2.1 ≤ 37; omega, by change S.2.2 ≤ 22; omega⟩,
                    ⟨by change H.1 ≤ 44; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 5; omega⟩, Or.inr box_1_16⟩
            · by_cases hsplit17 : S.1 ≤ 104
              · exact ⟨(104, 44, 22), (68, 10, 10),
                  ⟨by change S.1 ≤ 104; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 22; omega⟩,
                  ⟨by change H.1 ≤ 68; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_1_17⟩
              · exact ⟨(133, 44, 22), (49, 10, 10),
                  ⟨by change S.1 ≤ 133; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 22; omega⟩,
                  ⟨by change H.1 ≤ 49; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 10; omega⟩, Or.inr box_1_18⟩
        · by_cases hsplit19 : S.2.2 ≤ 10
          · exact ⟨(139, 44, 10), (20, 18, 18),
              ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 10; omega⟩,
              ⟨by change H.1 ≤ 20; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 18; omega⟩, Or.inr box_1_19⟩
          · exact ⟨(139, 44, 22), (20, 18, 11),
              ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 22; omega⟩,
              ⟨by change H.1 ≤ 20; omega, by change H.2.1 ≤ 18; omega, by change H.2.2 ≤ 11; omega⟩, Or.inr box_1_20⟩
      · by_cases hsplit21 : S.1 ≤ 91
        · exact ⟨(91, 48, 22), (109, 3, 3),
            ⟨by change S.1 ≤ 91; omega, by change S.2.1 ≤ 48; omega, by change S.2.2 ≤ 22; omega⟩,
            ⟨by change H.1 ≤ 109; omega, by change H.2.1 ≤ 3; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_1_21⟩
        · exact ⟨(139, 48, 22), (62, 3, 3),
            ⟨by change S.1 ≤ 139; omega, by change S.2.1 ≤ 48; omega, by change S.2.2 ≤ 22; omega⟩,
            ⟨by change H.1 ≤ 62; omega, by change H.2.1 ≤ 3; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_1_22⟩
  · exact ⟨(154, 48, 22), (14, 14, 14),
      ⟨by change S.1 ≤ 154; omega, by change S.2.1 ≤ 48; omega, by change S.2.2 ≤ 22; omega⟩,
      ⟨by change H.1 ≤ 14; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 14; omega⟩, Or.inr box_1_23⟩

end

end Koala7000.MiddleWindow7000
