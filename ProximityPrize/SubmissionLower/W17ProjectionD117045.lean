import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.W17ProjectionD11Rows7045PartBundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w17ProjectionD11Band1 : schedule 2751 2900 11 1 37 38000000000000000 ⟨3768466047071713,73494391760750048,142053634496376⟩ 1628661492121982 1 w17ProjectionD11Device1 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w17ProjectionD11Device1_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w17ProjectionD11Device2, 90, 1, 1, by omega, by omega, w17ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop8 : b ≤ 8
      · refine ⟨w17ProjectionD11Device3, 89, 2, 8, by omega, by omega, w17ProjectionD11Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop9 : b ≤ 9
        · refine ⟨w17ProjectionD11Device4, 90, 9, 9, by omega, by omega, w17ProjectionD11Device4_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop11 : b ≤ 11
          · refine ⟨w17ProjectionD11Device5, 89, 10, 11, by omega, by omega, w17ProjectionD11Device5_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop15 : b ≤ 15
            · refine ⟨w17ProjectionD11Device6, 89, 12, 15, by omega, by omega, w17ProjectionD11Device6_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop21 : b ≤ 21
              · refine ⟨w17ProjectionD11Device7, 89, 16, 21, by omega, by omega, w17ProjectionD11Device7_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop28 : b ≤ 28
                · refine ⟨w17ProjectionD11Device8, 89, 22, 28, by omega, by omega, w17ProjectionD11Device8_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  refine ⟨w17ProjectionD11Device9, 89, 29, 37, by omega, by omega, w17ProjectionD11Device9_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
  ·
    by_cases hstop16 : b ≤ 16
    · refine ⟨w17ProjectionD11Device3, 90, 1, 16, by omega, by omega, w17ProjectionD11Device3_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w17ProjectionD11Device10, 89, 17, 37, by omega, by omega, w17ProjectionD11Device10_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w17ProjectionD11Device11, 89, 1, 37, by omega, by omega, w17ProjectionD11Device11_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel
  ·
    refine ⟨w17ProjectionD11Device12, 89, 1, 37, by omega, by omega, w17ProjectionD11Device12_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w17ProjectionD11Band38 : schedule 2751 2900 11 38 60 38000000000000000 ⟨3776174129959095,72099228758133996,184609397526460⟩ 0 1 w17ProjectionD11Device1 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w17ProjectionD11Device1_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w17ProjectionD11Device2, 90, 1, 1, by omega, by omega, w17ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop8 : b ≤ 8
      · refine ⟨w17ProjectionD11Device3, 89, 2, 8, by omega, by omega, w17ProjectionD11Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop9 : b ≤ 9
        · refine ⟨w17ProjectionD11Device4, 90, 9, 9, by omega, by omega, w17ProjectionD11Device4_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop10 : b ≤ 10
          · refine ⟨w17ProjectionD11Device5, 89, 10, 10, by omega, by omega, w17ProjectionD11Device5_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop12 : b ≤ 12
            · refine ⟨w17ProjectionD11Device13, 89, 11, 12, by omega, by omega, w17ProjectionD11Device13_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop15 : b ≤ 15
              · refine ⟨w17ProjectionD11Device6, 89, 13, 15, by omega, by omega, w17ProjectionD11Device6_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop21 : b ≤ 21
                · refine ⟨w17ProjectionD11Device7, 89, 16, 21, by omega, by omega, w17ProjectionD11Device7_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  by_cases hstop28 : b ≤ 28
                  · refine ⟨w17ProjectionD11Device8, 89, 22, 28, by omega, by omega, w17ProjectionD11Device8_ok, by decide +kernel, ?_⟩
                    rw [if_neg (by omega)]
                    decide +kernel
                  ·
                    by_cases hstop38 : b ≤ 38
                    · refine ⟨w17ProjectionD11Device9, 89, 29, 38, by omega, by omega, w17ProjectionD11Device9_ok, by decide +kernel, ?_⟩
                      rw [if_neg (by omega)]
                      decide +kernel
                    ·
                      by_cases hstop46 : b ≤ 46
                      · refine ⟨w17ProjectionD11Device14, 89, 39, 46, by omega, by omega, w17ProjectionD11Device14_ok, by decide +kernel, ?_⟩
                        rw [if_neg (by omega)]
                        decide +kernel
                      ·
                        by_cases hstop55 : b ≤ 55
                        · refine ⟨w17ProjectionD11Device15, 89, 47, 55, by omega, by omega, w17ProjectionD11Device15_ok, by decide +kernel, ?_⟩
                          rw [if_neg (by omega)]
                          decide +kernel
                        ·
                          by_cases hstop58 : b ≤ 58
                          · refine ⟨w17ProjectionD11Device16, 89, 56, 58, by omega, by omega, w17ProjectionD11Device16_ok, by decide +kernel, ?_⟩
                            rw [if_neg (by omega)]
                            decide +kernel
                          ·
                            refine ⟨w17ProjectionD11Device17, 89, 59, 60, by omega, by omega, w17ProjectionD11Device17_ok, by decide +kernel, ?_⟩
                            rw [if_neg (by omega)]
                            decide +kernel
  ·
    by_cases hstop16 : b ≤ 16
    · refine ⟨w17ProjectionD11Device18, 89, 1, 16, by omega, by omega, w17ProjectionD11Device18_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop44 : b ≤ 44
      · refine ⟨w17ProjectionD11Device19, 89, 17, 44, by omega, by omega, w17ProjectionD11Device19_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨w17ProjectionD11Device9, 89, 45, 60, by omega, by omega, w17ProjectionD11Device9_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop55 : b ≤ 55
    · refine ⟨w17ProjectionD11Device20, 89, 1, 55, by omega, by omega, w17ProjectionD11Device20_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w17ProjectionD11Device8, 89, 56, 60, by omega, by omega, w17ProjectionD11Device8_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w17ProjectionD11Device12, 89, 1, 60, by omega, by omega, w17ProjectionD11Device12_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w17ProjectionD11Band61 : schedule 2751 2900 11 61 89 38000000000000000 ⟨3890194169114368,39751917612343287,1255508096635750⟩ 27558031398637392 8 w17ProjectionD11Device21 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w17ProjectionD11Device21_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop8 : b ≤ 8
    · refine ⟨w17ProjectionD11Device3, 89, 1, 8, by omega, by omega, w17ProjectionD11Device3_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop14 : b ≤ 14
      · refine ⟨w17ProjectionD11Device22, 89, 9, 14, by omega, by omega, w17ProjectionD11Device22_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop38 : b ≤ 38
        · refine ⟨w17ProjectionD11Device23, 89, 15, 38, by omega, by omega, w17ProjectionD11Device23_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          refine ⟨w17ProjectionD11Device24, 89, 39, 89, by omega, by omega, w17ProjectionD11Device24_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
  ·
    by_cases hstop21 : b ≤ 21
    · refine ⟨w17ProjectionD11Device25, 89, 1, 21, by omega, by omega, w17ProjectionD11Device25_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w17ProjectionD11Device26, 89, 22, 89, by omega, by omega, w17ProjectionD11Device26_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w17ProjectionD11Device27, 89, 1, 89, by omega, by omega, w17ProjectionD11Device27_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel
  ·
    refine ⟨w17ProjectionD11Device28, 89, 1, 89, by omega, by omega, w17ProjectionD11Device28_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w17ProjectionD11Band90 : schedule 2751 2900 11 90 140 38000000000000000 ⟨4202523483544369,56024942992828916,414782868676797⟩ 9577633259495045 1 w17ProjectionD11Device29 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w17ProjectionD11Device29_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w17ProjectionD11Device2, 90, 1, 1, by omega, by omega, w17ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop6 : b ≤ 6
      · refine ⟨w17ProjectionD11Device3, 89, 2, 6, by omega, by omega, w17ProjectionD11Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop15 : b ≤ 15
        · refine ⟨w17ProjectionD11Device30, 89, 7, 15, by omega, by omega, w17ProjectionD11Device30_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop42 : b ≤ 42
          · refine ⟨w17ProjectionD11Device31, 89, 16, 42, by omega, by omega, w17ProjectionD11Device31_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop80 : b ≤ 80
            · refine ⟨w17ProjectionD11Device32, 89, 43, 80, by omega, by omega, w17ProjectionD11Device32_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              refine ⟨w17ProjectionD11Device33, 89, 81, 140, by omega, by omega, w17ProjectionD11Device33_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
  ·
    by_cases hstop39 : b ≤ 39
    · refine ⟨w17ProjectionD11Device34, 89, 1, 39, by omega, by omega, w17ProjectionD11Device34_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w17ProjectionD11Device32, 89, 40, 140, by omega, by omega, w17ProjectionD11Device32_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop100 : b ≤ 100
    · refine ⟨w17ProjectionD11Device35, 89, 1, 100, by omega, by omega, w17ProjectionD11Device35_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w17ProjectionD11Device36, 89, 101, 140, by omega, by omega, w17ProjectionD11Device36_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w17ProjectionD11Device37, 89, 1, 140, by omega, by omega, w17ProjectionD11Device37_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w17ProjectionD11Band141 : schedule 2751 2900 11 141 235 38000000000000000 ⟨4020765056451373,48968294525971961,424215981747350⟩ 0 1 w17ProjectionD11Device38 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w17ProjectionD11Device38_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w17ProjectionD11Device2, 90, 1, 1, by omega, by omega, w17ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop5 : b ≤ 5
      · refine ⟨w17ProjectionD11Device18, 89, 2, 5, by omega, by omega, w17ProjectionD11Device18_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop14 : b ≤ 14
        · refine ⟨w17ProjectionD11Device39, 89, 6, 14, by omega, by omega, w17ProjectionD11Device39_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop42 : b ≤ 42
          · refine ⟨w17ProjectionD11Device40, 89, 15, 42, by omega, by omega, w17ProjectionD11Device40_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop116 : b ≤ 116
            · refine ⟨w17ProjectionD11Device41, 89, 43, 116, by omega, by omega, w17ProjectionD11Device41_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              refine ⟨w17ProjectionD11Device42, 89, 117, 235, by omega, by omega, w17ProjectionD11Device42_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
  ·
    by_cases hstop46 : b ≤ 46
    · refine ⟨w17ProjectionD11Device43, 89, 1, 46, by omega, by omega, w17ProjectionD11Device43_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop223 : b ≤ 223
      · refine ⟨w17ProjectionD11Device41, 89, 47, 223, by omega, by omega, w17ProjectionD11Device41_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨w17ProjectionD11Device44, 89, 224, 235, by omega, by omega, w17ProjectionD11Device44_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop113 : b ≤ 113
    · refine ⟨w17ProjectionD11Device45, 89, 1, 113, by omega, by omega, w17ProjectionD11Device45_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w17ProjectionD11Device44, 89, 114, 235, by omega, by omega, w17ProjectionD11Device44_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop207 : b ≤ 207
    · refine ⟨w17ProjectionD11Device46, 89, 1, 207, by omega, by omega, w17ProjectionD11Device46_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w17ProjectionD11Device47, 89, 208, 235, by omega, by omega, w17ProjectionD11Device47_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel

private theorem w17ProjectionD11Band236 : schedule 2751 2900 11 236 355 38000000000000000 ⟨4115657312677407,37158277207397216,408276303110365⟩ 0 1 w17ProjectionD11Device48 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w17ProjectionD11Device48_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w17ProjectionD11Device2, 90, 1, 1, by omega, by omega, w17ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop3 : b ≤ 3
      · refine ⟨w17ProjectionD11Device3, 89, 2, 3, by omega, by omega, w17ProjectionD11Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop4 : b ≤ 4
        · refine ⟨w17ProjectionD11Device49, 90, 4, 4, by omega, by omega, w17ProjectionD11Device49_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop10 : b ≤ 10
          · refine ⟨w17ProjectionD11Device50, 89, 5, 10, by omega, by omega, w17ProjectionD11Device50_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop27 : b ≤ 27
            · refine ⟨w17ProjectionD11Device51, 89, 11, 27, by omega, by omega, w17ProjectionD11Device51_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop74 : b ≤ 74
              · refine ⟨w17ProjectionD11Device52, 89, 28, 74, by omega, by omega, w17ProjectionD11Device52_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop166 : b ≤ 166
                · refine ⟨w17ProjectionD11Device53, 89, 75, 166, by omega, by omega, w17ProjectionD11Device53_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  refine ⟨w17ProjectionD11Device54, 89, 167, 355, by omega, by omega, w17ProjectionD11Device54_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
  ·
    by_cases hstop41 : b ≤ 41
    · refine ⟨w17ProjectionD11Device55, 89, 1, 41, by omega, by omega, w17ProjectionD11Device55_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop207 : b ≤ 207
      · refine ⟨w17ProjectionD11Device56, 89, 42, 207, by omega, by omega, w17ProjectionD11Device56_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨w17ProjectionD11Device57, 89, 208, 355, by omega, by omega, w17ProjectionD11Device57_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop118 : b ≤ 118
    · refine ⟨w17ProjectionD11Device58, 89, 1, 118, by omega, by omega, w17ProjectionD11Device58_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w17ProjectionD11Device57, 89, 119, 355, by omega, by omega, w17ProjectionD11Device57_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop222 : b ≤ 222
    · refine ⟨w17ProjectionD11Device59, 89, 1, 222, by omega, by omega, w17ProjectionD11Device59_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w17ProjectionD11Device57, 89, 223, 355, by omega, by omega, w17ProjectionD11Device57_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel

private theorem w17ProjectionD11Band356 : schedule 2751 2900 11 356 489 38000000000000000 ⟨3799636817694350,17355855395463686,437473626070108⟩ 16859602098275190 5 w17ProjectionD11Device60 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w17ProjectionD11Device60_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop2 : b ≤ 2
    · refine ⟨w17ProjectionD11Device2, 90, 1, 2, by omega, by omega, w17ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop3 : b ≤ 3
      · refine ⟨w17ProjectionD11Device61, 91, 3, 3, by omega, by omega, w17ProjectionD11Device61_ok, by decide +kernel, ?_⟩
        rw [if_pos (by omega)]
        decide +kernel
      ·
        by_cases hstop5 : b ≤ 5
        · refine ⟨w17ProjectionD11Device62, 89, 4, 5, by omega, by omega, w17ProjectionD11Device62_ok, by decide +kernel, ?_⟩
          rw [if_pos (by omega)]
          decide +kernel
        ·
          by_cases hstop6 : b ≤ 6
          · refine ⟨w17ProjectionD11Device63, 89, 6, 6, by omega, by omega, w17ProjectionD11Device63_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop9 : b ≤ 9
            · refine ⟨w17ProjectionD11Device64, 89, 7, 9, by omega, by omega, w17ProjectionD11Device64_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop15 : b ≤ 15
              · refine ⟨w17ProjectionD11Device65, 89, 10, 15, by omega, by omega, w17ProjectionD11Device65_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop25 : b ≤ 25
                · refine ⟨w17ProjectionD11Device66, 89, 16, 25, by omega, by omega, w17ProjectionD11Device66_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  by_cases hstop39 : b ≤ 39
                  · refine ⟨w17ProjectionD11Device67, 89, 26, 39, by omega, by omega, w17ProjectionD11Device67_ok, by decide +kernel, ?_⟩
                    rw [if_neg (by omega)]
                    decide +kernel
                  ·
                    by_cases hstop69 : b ≤ 69
                    · refine ⟨w17ProjectionD11Device68, 89, 40, 69, by omega, by omega, w17ProjectionD11Device68_ok, by decide +kernel, ?_⟩
                      rw [if_neg (by omega)]
                      decide +kernel
                    ·
                      by_cases hstop94 : b ≤ 94
                      · refine ⟨w17ProjectionD11Device69, 89, 70, 94, by omega, by omega, w17ProjectionD11Device69_ok, by decide +kernel, ?_⟩
                        rw [if_neg (by omega)]
                        decide +kernel
                      ·
                        by_cases hstop162 : b ≤ 162
                        · refine ⟨w17ProjectionD11Device70, 89, 95, 162, by omega, by omega, w17ProjectionD11Device70_ok, by decide +kernel, ?_⟩
                          rw [if_neg (by omega)]
                          decide +kernel
                        ·
                          by_cases hstop264 : b ≤ 264
                          · refine ⟨w17ProjectionD11Device71, 89, 163, 264, by omega, by omega, w17ProjectionD11Device71_ok, by decide +kernel, ?_⟩
                            rw [if_neg (by omega)]
                            decide +kernel
                          ·
                            refine ⟨w17ProjectionD11Device72, 89, 265, 489, by omega, by omega, w17ProjectionD11Device72_ok, by decide +kernel, ?_⟩
                            rw [if_neg (by omega)]
                            decide +kernel
  ·
    by_cases hstop20 : b ≤ 20
    · refine ⟨w17ProjectionD11Device73, 89, 1, 20, by omega, by omega, w17ProjectionD11Device73_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop64 : b ≤ 64
      · refine ⟨w17ProjectionD11Device74, 89, 21, 64, by omega, by omega, w17ProjectionD11Device74_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop176 : b ≤ 176
        · refine ⟨w17ProjectionD11Device69, 89, 65, 176, by omega, by omega, w17ProjectionD11Device69_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          refine ⟨w17ProjectionD11Device72, 89, 177, 489, by omega, by omega, w17ProjectionD11Device72_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
  ·
    by_cases hstop57 : b ≤ 57
    · refine ⟨w17ProjectionD11Device75, 89, 1, 57, by omega, by omega, w17ProjectionD11Device75_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop228 : b ≤ 228
      · refine ⟨w17ProjectionD11Device76, 89, 58, 228, by omega, by omega, w17ProjectionD11Device76_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨w17ProjectionD11Device77, 89, 229, 489, by omega, by omega, w17ProjectionD11Device77_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop109 : b ≤ 109
    · refine ⟨w17ProjectionD11Device78, 89, 1, 109, by omega, by omega, w17ProjectionD11Device78_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w17ProjectionD11Device70, 89, 110, 489, by omega, by omega, w17ProjectionD11Device70_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel

theorem projected2751_11_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2751 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 489)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 38000000000000000 := by
  by_cases hcut37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh w17ProjectionD11Band1 hp ha hpos (by omega) (by omega) hs hz
  ·
    by_cases hcut60 : a ≤ 60
    · exact schedule_count hlo hhi hl hh w17ProjectionD11Band38 hp ha hpos (by omega) (by omega) hs hz
    ·
      by_cases hcut89 : a ≤ 89
      · exact schedule_count hlo hhi hl hh w17ProjectionD11Band61 hp ha hpos (by omega) (by omega) hs hz
      ·
        by_cases hcut140 : a ≤ 140
        · exact schedule_count hlo hhi hl hh w17ProjectionD11Band90 hp ha hpos (by omega) (by omega) hs hz
        ·
          by_cases hcut235 : a ≤ 235
          · exact schedule_count hlo hhi hl hh w17ProjectionD11Band141 hp ha hpos (by omega) (by omega) hs hz
          ·
            by_cases hcut355 : a ≤ 355
            · exact schedule_count hlo hhi hl hh w17ProjectionD11Band236 hp ha hpos (by omega) (by omega) hs hz
            ·
              exact schedule_count hlo hhi hl hh w17ProjectionD11Band356 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected2751_11_7045

end Koala7039.Projection
