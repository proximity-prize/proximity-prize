import ProximityPrize.SubmissionLower.MiddlePrice7004Core

/-! Box cover for the 70.04 middle ladder using the two donor choices of
RKursatV (a7ca19ee) and the strengthened Hodge bound. Each leaf checks all
guards and the complete invoice against the uniform middle budget. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

namespace Koala7000.MiddlePrice7004
open Koala7000.Bezout3Cap
open Koala7000.MiddleBanks (win win0 win1 win2 win3 win4 win5)

-- Invoice 271638285472312277, slack 3033561011491073.
private theorem box_0_r0 : boxCertOK win0 (69, 21, 9) (140, 44, 18) (69, 21, 9) (140, 44, 9) 74 1 144 15 false = true := by decide +kernel

-- Invoice 265255306474903436, slack 9416540008899914.
private theorem box_0_r10 : boxCertOK win0 (69, 21, 9) (130, 34, 8) (69, 21, 9) (70, 44, 18) 74 1 144 15 false = true := by decide +kernel

-- Invoice 274589743253882013, slack 82103229921337.
private theorem box_0_r110 : boxCertOK win0 (69, 21, 9) (69, 34, 8) (69, 21, 9) (105, 44, 18) 74 1 144 15 false = true := by decide +kernel

-- Invoice 263002503672317140, slack 11669342811486210.
private theorem box_0_r1110 : boxCertOK win0 (34, 34, 8) (34, 34, 8) (140, 22, 18) (140, 22, 18) 144 15 144 15 true = true := by decide +kernel

-- Invoice 257752344626548019, slack 16919501857255331.
private theorem box_0_r1111 : boxCertOK win0 (34, 21, 8) (34, 21, 8) (140, 44, 18) (140, 44, 18) 144 15 144 15 true = true := by decide +kernel


private theorem cover_win0 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (140, 44, 18)) : CoverAt win0 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 140 ∧ S.2.1 + H.2.1 ≤ 44 ∧ S.2.2 + H.2.2 ≤ 18 := hc
  by_cases h_r : S.2.2 ≤ 9
  · exact ⟨(140, 44, 9), (140, 44, 18), ⟨by change S.1 ≤ 140; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 9; omega⟩,
      ⟨by change H.1 ≤ 140; omega, by change H.2.1 ≤ 44; omega, by change H.2.2 ≤ 18; omega⟩, Or.inl box_0_r0⟩
  · by_cases h_r1 : S.1 ≤ 70
    · exact ⟨(70, 44, 18), (130, 34, 8), ⟨by change S.1 ≤ 70; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 18; omega⟩,
        ⟨by change H.1 ≤ 130; omega, by change H.2.1 ≤ 34; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_0_r10⟩
    · by_cases h_r11 : S.1 ≤ 105
      · exact ⟨(105, 44, 18), (69, 34, 8), ⟨by change S.1 ≤ 105; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 18; omega⟩,
          ⟨by change H.1 ≤ 69; omega, by change H.2.1 ≤ 34; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_0_r110⟩
      · by_cases h_r111 : S.2.1 ≤ 22
        · exact ⟨(140, 22, 18), (34, 34, 8), ⟨by change S.1 ≤ 140; omega, by change S.2.1 ≤ 22; omega, by change S.2.2 ≤ 18; omega⟩,
            ⟨by change H.1 ≤ 34; omega, by change H.2.1 ≤ 34; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_0_r1110⟩
        · exact ⟨(140, 44, 18), (34, 21, 8), ⟨by change S.1 ≤ 140; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 18; omega⟩,
            ⟨by change H.1 ≤ 34; omega, by change H.2.1 ≤ 21; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_0_r1111⟩
-- Invoice 273235038559762550, slack 1436807924040800.
private theorem box_1_r0 : boxCertOK win1 (63, 19, 8) (143, 44, 20) (63, 19, 8) (143, 44, 10) 69 1 136 14 false = true := by decide +kernel

-- Invoice 263090535602465079, slack 11581310881338271.
private theorem box_1_r10 : boxCertOK win1 (63, 19, 8) (132, 33, 9) (63, 19, 8) (71, 44, 20) 69 1 136 14 false = true := by decide +kernel

-- Invoice 268781646530423302, slack 5890199953380048.
private theorem box_1_r1100 : boxCertOK win1 (63, 19, 8) (71, 33, 9) (63, 19, 8) (107, 44, 15) 69 1 136 14 false = true := by decide +kernel

-- Invoice 261650733556060693, slack 13021112927742657.
private theorem box_1_r11010 : boxCertOK win1 (63, 19, 8) (35, 33, 9) (63, 19, 8) (143, 22, 15) 69 1 136 14 false = true := by decide +kernel

-- Invoice 267347900833526033, slack 7323945650277317.
private theorem box_1_r11011 : boxCertOK win1 (35, 21, 9) (35, 21, 9) (143, 44, 15) (143, 44, 15) 136 14 136 14 true = true := by decide +kernel

-- Invoice 273076865521109788, slack 1594980962693562.
private theorem box_1_r1110 : boxCertOK win1 (63, 19, 8) (71, 28, 4) (63, 19, 8) (107, 44, 20) 69 1 136 14 false = true := by decide +kernel

-- Invoice 272648400167453491, slack 2023446316349859.
private theorem box_1_r1111 : boxCertOK win1 (35, 28, 4) (35, 28, 4) (143, 44, 20) (143, 44, 20) 136 14 136 14 true = true := by decide +kernel


private theorem cover_win1 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (143, 44, 20)) : CoverAt win1 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 143 ∧ S.2.1 + H.2.1 ≤ 44 ∧ S.2.2 + H.2.2 ≤ 20 := hc
  by_cases h_r : S.2.2 ≤ 10
  · exact ⟨(143, 44, 10), (143, 44, 20), ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 10; omega⟩,
      ⟨by change H.1 ≤ 143; omega, by change H.2.1 ≤ 44; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_1_r0⟩
  · by_cases h_r1 : S.1 ≤ 71
    · exact ⟨(71, 44, 20), (132, 33, 9), ⟨by change S.1 ≤ 71; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 20; omega⟩,
        ⟨by change H.1 ≤ 132; omega, by change H.2.1 ≤ 33; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_1_r10⟩
    · by_cases h_r11 : S.2.2 ≤ 15
      · by_cases h_r110 : S.1 ≤ 107
        · exact ⟨(107, 44, 15), (71, 33, 9), ⟨by change S.1 ≤ 107; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 15; omega⟩,
            ⟨by change H.1 ≤ 71; omega, by change H.2.1 ≤ 33; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_1_r1100⟩
        · by_cases h_r1101 : S.2.1 ≤ 22
          · exact ⟨(143, 22, 15), (35, 33, 9), ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 22; omega, by change S.2.2 ≤ 15; omega⟩,
              ⟨by change H.1 ≤ 35; omega, by change H.2.1 ≤ 33; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_1_r11010⟩
          · exact ⟨(143, 44, 15), (35, 21, 9), ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 15; omega⟩,
              ⟨by change H.1 ≤ 35; omega, by change H.2.1 ≤ 21; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_1_r11011⟩
      · by_cases h_r111 : S.1 ≤ 107
        · exact ⟨(107, 44, 20), (71, 28, 4), ⟨by change S.1 ≤ 107; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 71; omega, by change H.2.1 ≤ 28; omega, by change H.2.2 ≤ 4; omega⟩, Or.inl box_1_r1110⟩
        · exact ⟨(143, 44, 20), (35, 28, 4), ⟨by change S.1 ≤ 143; omega, by change S.2.1 ≤ 44; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 35; omega, by change H.2.1 ≤ 28; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_1_r1111⟩
-- Invoice 274516036587706740, slack 155809896096610.
private theorem box_2_r0 : boxCertOK win2 (53, 16, 6) (146, 46, 20) (53, 16, 6) (146, 46, 10) 75 1 145 15 false = true := by decide +kernel

-- Invoice 261016082580119849, slack 13655763903683501.
private theorem box_2_r10 : boxCertOK win2 (53, 16, 6) (135, 35, 9) (53, 16, 6) (73, 46, 20) 75 1 145 15 false = true := by decide +kernel

-- Invoice 259184848701303022, slack 15486997782500328.
private theorem box_2_r110 : boxCertOK win2 (53, 16, 6) (72, 35, 9) (53, 16, 6) (146, 23, 20) 75 1 145 15 false = true := by decide +kernel

-- Invoice 269368907290488240, slack 5302939193315110.
private theorem box_2_r1110 : boxCertOK win2 (53, 16, 6) (72, 22, 9) (53, 16, 6) (110, 46, 20) 75 1 145 15 false = true := by decide +kernel

-- Invoice 270504481353904627, slack 4167365129898723.
private theorem box_2_r11110 : boxCertOK win2 (53, 16, 6) (35, 22, 9) (53, 16, 6) (146, 35, 20) 75 1 145 15 false = true := by decide +kernel

-- Invoice 267304646610976362, slack 7367199872826988.
private theorem box_2_r11111 : boxCertOK win2 (35, 10, 9) (35, 10, 9) (146, 46, 20) (146, 46, 20) 145 15 145 15 true = true := by decide +kernel


private theorem cover_win2 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (146, 46, 20)) : CoverAt win2 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 146 ∧ S.2.1 + H.2.1 ≤ 46 ∧ S.2.2 + H.2.2 ≤ 20 := hc
  by_cases h_r : S.2.2 ≤ 10
  · exact ⟨(146, 46, 10), (146, 46, 20), ⟨by change S.1 ≤ 146; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 10; omega⟩,
      ⟨by change H.1 ≤ 146; omega, by change H.2.1 ≤ 46; omega, by change H.2.2 ≤ 20; omega⟩, Or.inl box_2_r0⟩
  · by_cases h_r1 : S.1 ≤ 73
    · exact ⟨(73, 46, 20), (135, 35, 9), ⟨by change S.1 ≤ 73; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
        ⟨by change H.1 ≤ 135; omega, by change H.2.1 ≤ 35; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_2_r10⟩
    · by_cases h_r11 : S.2.1 ≤ 23
      · exact ⟨(146, 23, 20), (72, 35, 9), ⟨by change S.1 ≤ 146; omega, by change S.2.1 ≤ 23; omega, by change S.2.2 ≤ 20; omega⟩,
          ⟨by change H.1 ≤ 72; omega, by change H.2.1 ≤ 35; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_2_r110⟩
      · by_cases h_r111 : S.1 ≤ 110
        · exact ⟨(110, 46, 20), (72, 22, 9), ⟨by change S.1 ≤ 110; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
            ⟨by change H.1 ≤ 72; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_2_r1110⟩
        · by_cases h_r1111 : S.2.1 ≤ 35
          · exact ⟨(146, 35, 20), (35, 22, 9), ⟨by change S.1 ≤ 146; omega, by change S.2.1 ≤ 35; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 35; omega, by change H.2.1 ≤ 22; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_2_r11110⟩
          · exact ⟨(146, 46, 20), (35, 10, 9), ⟨by change S.1 ≤ 146; omega, by change S.2.1 ≤ 46; omega, by change S.2.2 ≤ 20; omega⟩,
              ⟨by change H.1 ≤ 35; omega, by change H.2.1 ≤ 10; omega, by change H.2.2 ≤ 9; omega⟩, Or.inr box_2_r11111⟩
-- Invoice 272357341362526313, slack 2314505121277037.
private theorem box_3_r00 : boxCertOK win3 (49, 15, 6) (128, 40, 17) (49, 15, 6) (128, 20, 8) 70 1 130 12 false = true := by decide +kernel

-- Invoice 272274947697790909, slack 2396898786012441.
private theorem box_3_r010 : boxCertOK win3 (49, 15, 6) (107, 19, 17) (49, 15, 6) (128, 30, 8) 70 1 130 12 false = true := by decide +kernel

-- Invoice 273207189922876006, slack 1464656560927344.
private theorem box_3_r011 : boxCertOK win3 (49, 15, 6) (97, 9, 9) (49, 15, 6) (128, 40, 8) 70 1 130 12 false = true := by decide +kernel

-- Invoice 271082478764228090, slack 3589367719575260.
private theorem box_3_r10 : boxCertOK win3 (49, 15, 6) (119, 31, 8) (49, 15, 6) (64, 40, 17) 70 1 130 12 false = true := by decide +kernel

-- Invoice 268987643663891923, slack 5684202819911427.
private theorem box_3_r1100 : boxCertOK win3 (49, 15, 6) (63, 31, 8) (49, 15, 6) (128, 20, 13) 70 1 130 12 false = true := by decide +kernel

-- Invoice 273727910941582685, slack 943935542220665.
private theorem box_3_r11010 : boxCertOK win3 (49, 15, 6) (63, 19, 8) (49, 15, 6) (96, 40, 13) 70 1 130 12 false = true := by decide +kernel

-- Invoice 274494555914107890, slack 177290569695460.
private theorem box_3_r110110 : boxCertOK win3 (49, 15, 6) (31, 19, 8) (49, 15, 6) (128, 30, 13) 70 1 130 12 false = true := by decide +kernel

-- Invoice 262254135438199384, slack 12417711045603966.
private theorem box_3_r110111 : boxCertOK win3 (31, 9, 8) (31, 9, 8) (128, 40, 13) (128, 40, 13) 130 12 130 12 true = true := by decide +kernel

-- Invoice 267001497942511893, slack 7670348541291457.
private theorem box_3_r11100 : boxCertOK win3 (49, 15, 6) (63, 26, 3) (49, 15, 6) (96, 20, 17) 70 1 130 12 false = true := by decide +kernel

-- Invoice 272188755983917054, slack 2483090499886296.
private theorem box_3_r111010 : boxCertOK win3 (49, 15, 6) (63, 19, 3) (49, 15, 6) (96, 30, 17) 70 1 130 12 false = true := by decide +kernel

-- Invoice 271125102891404992, slack 3546743592398358.
private theorem box_3_r111011 : boxCertOK win3 (63, 9, 3) (63, 9, 3) (96, 40, 17) (96, 40, 17) 130 12 130 12 true = true := by decide +kernel

-- Invoice 269670634602171193, slack 5001211881632157.
private theorem box_3_r11110 : boxCertOK win3 (49, 15, 6) (31, 26, 3) (49, 15, 6) (128, 20, 17) 70 1 130 12 false = true := by decide +kernel

-- Invoice 271046914875075612, slack 3624931608727738.
private theorem box_3_r11111 : boxCertOK win3 (31, 19, 3) (31, 19, 3) (128, 40, 17) (128, 40, 17) 130 12 130 12 true = true := by decide +kernel


private theorem cover_win3 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (128, 40, 17)) : CoverAt win3 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 128 ∧ S.2.1 + H.2.1 ≤ 40 ∧ S.2.2 + H.2.2 ≤ 17 := hc
  by_cases h_r : S.2.2 ≤ 8
  · by_cases h_r0 : S.2.1 ≤ 20
    · exact ⟨(128, 20, 8), (128, 40, 17), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 20; omega, by change S.2.2 ≤ 8; omega⟩,
        ⟨by change H.1 ≤ 128; omega, by change H.2.1 ≤ 40; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_3_r00⟩
    · by_cases h_r01 : S.2.1 ≤ 30
      · exact ⟨(128, 30, 8), (107, 19, 17), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 8; omega⟩,
          ⟨by change H.1 ≤ 107; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_3_r010⟩
      · exact ⟨(128, 40, 8), (97, 9, 9), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 8; omega⟩,
          ⟨by change H.1 ≤ 97; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_3_r011⟩
  · by_cases h_r1 : S.1 ≤ 64
    · exact ⟨(64, 40, 17), (119, 31, 8), ⟨by change S.1 ≤ 64; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
        ⟨by change H.1 ≤ 119; omega, by change H.2.1 ≤ 31; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_3_r10⟩
    · by_cases h_r11 : S.2.2 ≤ 13
      · by_cases h_r110 : S.2.1 ≤ 20
        · exact ⟨(128, 20, 13), (63, 31, 8), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 20; omega, by change S.2.2 ≤ 13; omega⟩,
            ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 31; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_3_r1100⟩
        · by_cases h_r1101 : S.1 ≤ 96
          · exact ⟨(96, 40, 13), (63, 19, 8), ⟨by change S.1 ≤ 96; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 13; omega⟩,
              ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_3_r11010⟩
          · by_cases h_r11011 : S.2.1 ≤ 30
            · exact ⟨(128, 30, 13), (31, 19, 8), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 13; omega⟩,
                ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_3_r110110⟩
            · exact ⟨(128, 40, 13), (31, 9, 8), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 13; omega⟩,
                ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_3_r110111⟩
      · by_cases h_r111 : S.1 ≤ 96
        · by_cases h_r1110 : S.2.1 ≤ 20
          · exact ⟨(96, 20, 17), (63, 26, 3), ⟨by change S.1 ≤ 96; omega, by change S.2.1 ≤ 20; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 26; omega, by change H.2.2 ≤ 3; omega⟩, Or.inl box_3_r11100⟩
          · by_cases h_r11101 : S.2.1 ≤ 30
            · exact ⟨(96, 30, 17), (63, 19, 3), ⟨by change S.1 ≤ 96; omega, by change S.2.1 ≤ 30; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 3; omega⟩, Or.inl box_3_r111010⟩
            · exact ⟨(96, 40, 17), (63, 9, 3), ⟨by change S.1 ≤ 96; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_3_r111011⟩
        · by_cases h_r1111 : S.2.1 ≤ 20
          · exact ⟨(128, 20, 17), (31, 26, 3), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 20; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 26; omega, by change H.2.2 ≤ 3; omega⟩, Or.inl box_3_r11110⟩
          · exact ⟨(128, 40, 17), (31, 19, 3), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 40; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_3_r11111⟩
-- Invoice 271883885079404037, slack 2787961404399313.
private theorem box_4_r00 : boxCertOK win4 (46, 14, 6) (128, 39, 17) (46, 14, 6) (128, 19, 8) 70 1 131 12 false = true := by decide +kernel

-- Invoice 271630056847036577, slack 3041789636766773.
private theorem box_4_r010 : boxCertOK win4 (46, 14, 6) (108, 19, 17) (46, 14, 6) (128, 29, 8) 70 1 131 12 false = true := by decide +kernel

-- Invoice 272507414528829726, slack 2164431954973624.
private theorem box_4_r011 : boxCertOK win4 (46, 14, 6) (98, 9, 9) (46, 14, 6) (128, 39, 8) 70 1 131 12 false = true := by decide +kernel

-- Invoice 270731971637250759, slack 3939874846552591.
private theorem box_4_r10 : boxCertOK win4 (46, 14, 6) (119, 30, 8) (46, 14, 6) (64, 39, 17) 70 1 131 12 false = true := by decide +kernel

-- Invoice 267747971196486591, slack 6923875287316759.
private theorem box_4_r1100 : boxCertOK win4 (46, 14, 6) (63, 30, 8) (46, 14, 6) (128, 19, 13) 70 1 131 12 false = true := by decide +kernel

-- Invoice 272582023952471926, slack 2089822531331424.
private theorem box_4_r11010 : boxCertOK win4 (46, 14, 6) (63, 19, 8) (46, 14, 6) (96, 39, 13) 70 1 131 12 false = true := by decide +kernel

-- Invoice 273115373142293965, slack 1556473341509385.
private theorem box_4_r110110 : boxCertOK win4 (46, 14, 6) (31, 19, 8) (46, 14, 6) (128, 29, 13) 70 1 131 12 false = true := by decide +kernel

-- Invoice 265814169727896521, slack 8857676755906829.
private theorem box_4_r110111 : boxCertOK win4 (31, 9, 8) (31, 9, 8) (128, 39, 13) (128, 39, 13) 131 12 131 12 true = true := by decide +kernel

-- Invoice 265593220459279435, slack 9078626024523915.
private theorem box_4_r11100 : boxCertOK win4 (46, 14, 6) (63, 25, 3) (46, 14, 6) (96, 19, 17) 70 1 131 12 false = true := by decide +kernel

-- Invoice 270868966650555994, slack 3802879833247356.
private theorem box_4_r111010 : boxCertOK win4 (46, 14, 6) (63, 19, 3) (46, 14, 6) (96, 29, 17) 70 1 131 12 false = true := by decide +kernel

-- Invoice 271436664310728543, slack 3235182173074807.
private theorem box_4_r1110110 : boxCertOK win4 (63, 9, 3) (63, 9, 3) (80, 39, 17) (80, 39, 17) 131 12 131 12 true = true := by decide +kernel

-- Invoice 261252777638114043, slack 13419068845689307.
private theorem box_4_r1110111 : boxCertOK win4 (47, 9, 3) (47, 9, 3) (96, 39, 17) (96, 39, 17) 131 12 131 12 true = true := by decide +kernel

-- Invoice 268034185495622161, slack 6637660988181189.
private theorem box_4_r11110 : boxCertOK win4 (46, 14, 6) (31, 25, 3) (46, 14, 6) (128, 19, 17) 70 1 131 12 false = true := by decide +kernel

-- Invoice 267928593162887291, slack 6743253320916059.
private theorem box_4_r111110 : boxCertOK win4 (31, 19, 3) (31, 19, 3) (128, 29, 17) (128, 29, 17) 131 12 131 12 true = true := by decide +kernel

-- Invoice 255094465577002029, slack 19577380906801321.
private theorem box_4_r111111 : boxCertOK win4 (31, 9, 3) (31, 9, 3) (128, 39, 17) (128, 39, 17) 131 12 131 12 true = true := by decide +kernel


private theorem cover_win4 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (128, 39, 17)) : CoverAt win4 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 128 ∧ S.2.1 + H.2.1 ≤ 39 ∧ S.2.2 + H.2.2 ≤ 17 := hc
  by_cases h_r : S.2.2 ≤ 8
  · by_cases h_r0 : S.2.1 ≤ 19
    · exact ⟨(128, 19, 8), (128, 39, 17), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 19; omega, by change S.2.2 ≤ 8; omega⟩,
        ⟨by change H.1 ≤ 128; omega, by change H.2.1 ≤ 39; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_4_r00⟩
    · by_cases h_r01 : S.2.1 ≤ 29
      · exact ⟨(128, 29, 8), (108, 19, 17), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 8; omega⟩,
          ⟨by change H.1 ≤ 108; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_4_r010⟩
      · exact ⟨(128, 39, 8), (98, 9, 9), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 8; omega⟩,
          ⟨by change H.1 ≤ 98; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_4_r011⟩
  · by_cases h_r1 : S.1 ≤ 64
    · exact ⟨(64, 39, 17), (119, 30, 8), ⟨by change S.1 ≤ 64; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 17; omega⟩,
        ⟨by change H.1 ≤ 119; omega, by change H.2.1 ≤ 30; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_4_r10⟩
    · by_cases h_r11 : S.2.2 ≤ 13
      · by_cases h_r110 : S.2.1 ≤ 19
        · exact ⟨(128, 19, 13), (63, 30, 8), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 19; omega, by change S.2.2 ≤ 13; omega⟩,
            ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 30; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_4_r1100⟩
        · by_cases h_r1101 : S.1 ≤ 96
          · exact ⟨(96, 39, 13), (63, 19, 8), ⟨by change S.1 ≤ 96; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 13; omega⟩,
              ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_4_r11010⟩
          · by_cases h_r11011 : S.2.1 ≤ 29
            · exact ⟨(128, 29, 13), (31, 19, 8), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 13; omega⟩,
                ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_4_r110110⟩
            · exact ⟨(128, 39, 13), (31, 9, 8), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 13; omega⟩,
                ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_4_r110111⟩
      · by_cases h_r111 : S.1 ≤ 96
        · by_cases h_r1110 : S.2.1 ≤ 19
          · exact ⟨(96, 19, 17), (63, 25, 3), ⟨by change S.1 ≤ 96; omega, by change S.2.1 ≤ 19; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 25; omega, by change H.2.2 ≤ 3; omega⟩, Or.inl box_4_r11100⟩
          · by_cases h_r11101 : S.2.1 ≤ 29
            · exact ⟨(96, 29, 17), (63, 19, 3), ⟨by change S.1 ≤ 96; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 3; omega⟩, Or.inl box_4_r111010⟩
            · by_cases h_r111011 : S.1 ≤ 80
              · exact ⟨(80, 39, 17), (63, 9, 3), ⟨by change S.1 ≤ 80; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 17; omega⟩,
                  ⟨by change H.1 ≤ 63; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_4_r1110110⟩
              · exact ⟨(96, 39, 17), (47, 9, 3), ⟨by change S.1 ≤ 96; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 17; omega⟩,
                  ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_4_r1110111⟩
        · by_cases h_r1111 : S.2.1 ≤ 19
          · exact ⟨(128, 19, 17), (31, 25, 3), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 19; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 25; omega, by change H.2.2 ≤ 3; omega⟩, Or.inl box_4_r11110⟩
          · by_cases h_r11111 : S.2.1 ≤ 29
            · exact ⟨(128, 29, 17), (31, 19, 3), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 29; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 19; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_4_r111110⟩
            · exact ⟨(128, 39, 17), (31, 9, 3), ⟨by change S.1 ≤ 128; omega, by change S.2.1 ≤ 39; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_4_r111111⟩
-- Invoice 271424945292033443, slack 3246901191769907.
private theorem box_5_r000 : boxCertOK win5 (45, 13, 5) (129, 41, 17) (45, 13, 5) (129, 10, 8) 73 1 130 12 false = true := by decide +kernel

-- Invoice 272016337561843385, slack 2655508921959965.
private theorem box_5_r001 : boxCertOK win5 (45, 13, 5) (118, 30, 17) (45, 13, 5) (129, 20, 8) 73 1 130 12 false = true := by decide +kernel

-- Invoice 274254622658655705, slack 417223825147645.
private theorem box_5_r010 : boxCertOK win5 (45, 13, 5) (108, 20, 17) (45, 13, 5) (129, 31, 8) 73 1 130 12 false = true := by decide +kernel

-- Invoice 274160433571179481, slack 511412912623869.
private theorem box_5_r011 : boxCertOK win5 (45, 13, 5) (97, 9, 9) (45, 13, 5) (129, 41, 8) 73 1 130 12 false = true := by decide +kernel

-- Invoice 273184985897901188, slack 1486860585902162.
private theorem box_5_r10 : boxCertOK win5 (45, 13, 5) (120, 32, 8) (45, 13, 5) (64, 41, 17) 73 1 130 12 false = true := by decide +kernel

-- Invoice 271125569365677426, slack 3546277118125924.
private theorem box_5_r110 : boxCertOK win5 (45, 13, 5) (64, 32, 8) (45, 13, 5) (129, 20, 17) 73 1 130 12 false = true := by decide +kernel

-- Invoice 272833449138705856, slack 1838397345097494.
private theorem box_5_r11100 : boxCertOK win5 (45, 13, 5) (64, 20, 8) (45, 13, 5) (97, 31, 17) 73 1 130 12 false = true := by decide +kernel

-- Invoice 272538662137574660, slack 2133184346228690.
private theorem box_5_r1110100 : boxCertOK win5 (45, 13, 5) (64, 9, 8) (45, 13, 5) (97, 36, 13) 73 1 130 12 false = true := by decide +kernel

-- Invoice 271877093798655358, slack 2794752685147992.
private theorem box_5_r11101010 : boxCertOK win5 (45, 13, 5) (64, 9, 3) (45, 13, 5) (81, 36, 17) 73 1 130 12 false = true := by decide +kernel

-- Invoice 264127300361581824, slack 10544546122221526.
private theorem box_5_r11101011 : boxCertOK win5 (47, 9, 3) (47, 9, 3) (97, 36, 17) (97, 36, 17) 130 12 130 12 true = true := by decide +kernel

-- Invoice 274233709979040706, slack 438136504762644.
private theorem box_5_r111011 : boxCertOK win5 (64, 4, 4) (64, 4, 4) (97, 41, 17) (97, 41, 17) 130 12 130 12 true = true := by decide +kernel

-- Invoice 272956229351174639, slack 1715617132628711.
private theorem box_5_r1111000 : boxCertOK win5 (45, 13, 5) (31, 20, 8) (45, 13, 5) (113, 31, 13) 73 1 130 12 false = true := by decide +kernel

-- Invoice 264480824224085811, slack 10191022259717539.
private theorem box_5_r1111001 : boxCertOK win5 (15, 15, 8) (15, 15, 8) (129, 31, 13) (129, 31, 13) 130 12 130 12 true = true := by decide +kernel

-- Invoice 271593853243449339, slack 3077993240354011.
private theorem box_5_r1111010 : boxCertOK win5 (31, 20, 3) (31, 20, 3) (129, 26, 17) (129, 26, 17) 130 12 130 12 true = true := by decide +kernel

-- Invoice 263457065470031368, slack 11214781013771982.
private theorem box_5_r1111011 : boxCertOK win5 (31, 14, 3) (31, 14, 3) (129, 31, 17) (129, 31, 17) 130 12 130 12 true = true := by decide +kernel

-- Invoice 271030986381900834, slack 3640860101902516.
private theorem box_5_r111110 : boxCertOK win5 (31, 9, 8) (31, 9, 8) (129, 41, 13) (129, 41, 13) 130 12 130 12 true = true := by decide +kernel

-- Invoice 260481818289108641, slack 14190028194694709.
private theorem box_5_r111111 : boxCertOK win5 (31, 9, 3) (31, 9, 3) (129, 41, 17) (129, 41, 17) 130 12 130 12 true = true := by decide +kernel


private theorem cover_win5 (S H : Cap3) (hs : Chamber3 S) (hm : Chamber3 H)
    (hc : leCap3 (addCap3 S H) (129, 41, 17)) : CoverAt win5 S H := by
  obtain ⟨hsu, hst⟩ := hs
  obtain ⟨hmu, hmt⟩ := hm
  obtain ⟨hd, ht, hu⟩ : S.1 + H.1 ≤ 129 ∧ S.2.1 + H.2.1 ≤ 41 ∧ S.2.2 + H.2.2 ≤ 17 := hc
  by_cases h_r : S.2.2 ≤ 8
  · by_cases h_r0 : S.2.1 ≤ 20
    · by_cases h_r00 : S.2.1 ≤ 10
      · exact ⟨(129, 10, 8), (129, 41, 17), ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 10; omega, by change S.2.2 ≤ 8; omega⟩,
          ⟨by change H.1 ≤ 129; omega, by change H.2.1 ≤ 41; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_5_r000⟩
      · exact ⟨(129, 20, 8), (118, 30, 17), ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 20; omega, by change S.2.2 ≤ 8; omega⟩,
          ⟨by change H.1 ≤ 118; omega, by change H.2.1 ≤ 30; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_5_r001⟩
    · by_cases h_r01 : S.2.1 ≤ 31
      · exact ⟨(129, 31, 8), (108, 20, 17), ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 31; omega, by change S.2.2 ≤ 8; omega⟩,
          ⟨by change H.1 ≤ 108; omega, by change H.2.1 ≤ 20; omega, by change H.2.2 ≤ 17; omega⟩, Or.inl box_5_r010⟩
      · exact ⟨(129, 41, 8), (97, 9, 9), ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 8; omega⟩,
          ⟨by change H.1 ≤ 97; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 9; omega⟩, Or.inl box_5_r011⟩
  · by_cases h_r1 : S.1 ≤ 64
    · exact ⟨(64, 41, 17), (120, 32, 8), ⟨by change S.1 ≤ 64; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 17; omega⟩,
        ⟨by change H.1 ≤ 120; omega, by change H.2.1 ≤ 32; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_5_r10⟩
    · by_cases h_r11 : S.2.1 ≤ 20
      · exact ⟨(129, 20, 17), (64, 32, 8), ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 20; omega, by change S.2.2 ≤ 17; omega⟩,
          ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 32; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_5_r110⟩
      · by_cases h_r111 : S.1 ≤ 97
        · by_cases h_r1110 : S.2.1 ≤ 31
          · exact ⟨(97, 31, 17), (64, 20, 8), ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 31; omega, by change S.2.2 ≤ 17; omega⟩,
              ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 20; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_5_r11100⟩
          · by_cases h_r11101 : S.2.1 ≤ 36
            · by_cases h_r111010 : S.2.2 ≤ 13
              · exact ⟨(97, 36, 13), (64, 9, 8), ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 13; omega⟩,
                  ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_5_r1110100⟩
              · by_cases h_r1110101 : S.1 ≤ 81
                · exact ⟨(81, 36, 17), (64, 9, 3), ⟨by change S.1 ≤ 81; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 17; omega⟩,
                    ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 3; omega⟩, Or.inl box_5_r11101010⟩
                · exact ⟨(97, 36, 17), (47, 9, 3), ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 36; omega, by change S.2.2 ≤ 17; omega⟩,
                    ⟨by change H.1 ≤ 47; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_5_r11101011⟩
            · exact ⟨(97, 41, 17), (64, 4, 4), ⟨by change S.1 ≤ 97; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 64; omega, by change H.2.1 ≤ 4; omega, by change H.2.2 ≤ 4; omega⟩, Or.inr box_5_r111011⟩
        · by_cases h_r1111 : S.2.1 ≤ 31
          · by_cases h_r11110 : S.2.2 ≤ 13
            · by_cases h_r111100 : S.1 ≤ 113
              · exact ⟨(113, 31, 13), (31, 20, 8), ⟨by change S.1 ≤ 113; omega, by change S.2.1 ≤ 31; omega, by change S.2.2 ≤ 13; omega⟩,
                  ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 20; omega, by change H.2.2 ≤ 8; omega⟩, Or.inl box_5_r1111000⟩
              · exact ⟨(129, 31, 13), (15, 15, 8), ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 31; omega, by change S.2.2 ≤ 13; omega⟩,
                  ⟨by change H.1 ≤ 15; omega, by change H.2.1 ≤ 15; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_5_r1111001⟩
            · by_cases h_r111101 : S.2.1 ≤ 26
              · exact ⟨(129, 26, 17), (31, 20, 3), ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 26; omega, by change S.2.2 ≤ 17; omega⟩,
                  ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 20; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_5_r1111010⟩
              · exact ⟨(129, 31, 17), (31, 14, 3), ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 31; omega, by change S.2.2 ≤ 17; omega⟩,
                  ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 14; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_5_r1111011⟩
          · by_cases h_r11111 : S.2.2 ≤ 13
            · exact ⟨(129, 41, 13), (31, 9, 8), ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 13; omega⟩,
                ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 8; omega⟩, Or.inr box_5_r111110⟩
            · exact ⟨(129, 41, 17), (31, 9, 3), ⟨by change S.1 ≤ 129; omega, by change S.2.1 ≤ 41; omega, by change S.2.2 ≤ 17; omega⟩,
                ⟨by change H.1 ≤ 31; omega, by change H.2.1 ≤ 9; omega, by change H.2.2 ≤ 3; omega⟩, Or.inr box_5_r111111⟩

theorem cover_window : PriceChecks := by
  intro i S H hs hm hc
  fin_cases i
  · exact cover_win0 S H hs hm hc
  · exact cover_win1 S H hs hm hc
  · exact cover_win2 S H hs hm hc
  · exact cover_win3 S H hs hm hc
  · exact cover_win4 S H hs hm hc
  · exact cover_win5 S H hs hm hc

end Koala7000.MiddlePrice7004
