import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.Upper2901ProjectionD11Rows7045PartBundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem upper2901ProjectionD11Band1 : schedule 2901 3100 11 1 37 36500000000000000 ⟨3425514726748520,72813014966052304,10200000000000⟩ 0 1 upper2901ProjectionD11Device1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper2901ProjectionD11Device1_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper2901ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper2901ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop8 : b ≤ 8
      · refine ⟨upper2901ProjectionD11Device2, 89, 2, 8, by omega, by omega, upper2901ProjectionD11Device2_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop9 : b ≤ 9
        · refine ⟨upper2901ProjectionD11Device3, 90, 9, 9, by omega, by omega, upper2901ProjectionD11Device3_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop11 : b ≤ 11
          · refine ⟨upper2901ProjectionD11Device4, 89, 10, 11, by omega, by omega, upper2901ProjectionD11Device4_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop15 : b ≤ 15
            · refine ⟨upper2901ProjectionD11Device5, 89, 12, 15, by omega, by omega, upper2901ProjectionD11Device5_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop21 : b ≤ 21
              · refine ⟨upper2901ProjectionD11Device6, 89, 16, 21, by omega, by omega, upper2901ProjectionD11Device6_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop30 : b ≤ 30
                · refine ⟨upper2901ProjectionD11Device7, 89, 22, 30, by omega, by omega, upper2901ProjectionD11Device7_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  refine ⟨upper2901ProjectionD11Device8, 89, 31, 37, by omega, by omega, upper2901ProjectionD11Device8_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
  ·
    by_cases hstop17 : b ≤ 17
    · refine ⟨upper2901ProjectionD11Device9, 89, 1, 17, by omega, by omega, upper2901ProjectionD11Device9_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper2901ProjectionD11Device6, 89, 18, 37, by omega, by omega, upper2901ProjectionD11Device6_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨upper2901ProjectionD11Device10, 89, 1, 37, by omega, by omega, upper2901ProjectionD11Device10_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel
  ·
    refine ⟨upper2901ProjectionD11Device11, 89, 1, 37, by omega, by omega, upper2901ProjectionD11Device11_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem upper2901ProjectionD11Band38 : schedule 2901 3100 11 38 60 36500000000000000 ⟨3362764101570856,70585953015218678,98326604975546⟩ 0 1 upper2901ProjectionD11Device1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper2901ProjectionD11Device1_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper2901ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper2901ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop8 : b ≤ 8
      · refine ⟨upper2901ProjectionD11Device12, 89, 2, 8, by omega, by omega, upper2901ProjectionD11Device12_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop9 : b ≤ 9
        · refine ⟨upper2901ProjectionD11Device13, 90, 9, 9, by omega, by omega, upper2901ProjectionD11Device13_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop11 : b ≤ 11
          · refine ⟨upper2901ProjectionD11Device4, 89, 10, 11, by omega, by omega, upper2901ProjectionD11Device4_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop15 : b ≤ 15
            · refine ⟨upper2901ProjectionD11Device5, 89, 12, 15, by omega, by omega, upper2901ProjectionD11Device5_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop21 : b ≤ 21
              · refine ⟨upper2901ProjectionD11Device6, 89, 16, 21, by omega, by omega, upper2901ProjectionD11Device6_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop31 : b ≤ 31
                · refine ⟨upper2901ProjectionD11Device14, 89, 22, 31, by omega, by omega, upper2901ProjectionD11Device14_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  by_cases hstop40 : b ≤ 40
                  · refine ⟨upper2901ProjectionD11Device15, 89, 32, 40, by omega, by omega, upper2901ProjectionD11Device15_ok, by decide +kernel, ?_⟩
                    rw [if_neg (by omega)]
                    decide +kernel
                  ·
                    by_cases hstop50 : b ≤ 50
                    · refine ⟨upper2901ProjectionD11Device16, 89, 41, 50, by omega, by omega, upper2901ProjectionD11Device16_ok, by decide +kernel, ?_⟩
                      rw [if_neg (by omega)]
                      decide +kernel
                    ·
                      by_cases hstop58 : b ≤ 58
                      · refine ⟨upper2901ProjectionD11Device17, 89, 51, 58, by omega, by omega, upper2901ProjectionD11Device17_ok, by decide +kernel, ?_⟩
                        rw [if_neg (by omega)]
                        decide +kernel
                      ·
                        refine ⟨upper2901ProjectionD11Device18, 89, 59, 60, by omega, by omega, upper2901ProjectionD11Device18_ok, by decide +kernel, ?_⟩
                        rw [if_neg (by omega)]
                        decide +kernel
  ·
    by_cases hstop17 : b ≤ 17
    · refine ⟨upper2901ProjectionD11Device19, 89, 1, 17, by omega, by omega, upper2901ProjectionD11Device19_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop49 : b ≤ 49
      · refine ⟨upper2901ProjectionD11Device20, 89, 18, 49, by omega, by omega, upper2901ProjectionD11Device20_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨upper2901ProjectionD11Device8, 89, 50, 60, by omega, by omega, upper2901ProjectionD11Device8_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop55 : b ≤ 55
    · refine ⟨upper2901ProjectionD11Device21, 89, 1, 55, by omega, by omega, upper2901ProjectionD11Device21_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper2901ProjectionD11Device18, 89, 56, 60, by omega, by omega, upper2901ProjectionD11Device18_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨upper2901ProjectionD11Device11, 89, 1, 60, by omega, by omega, upper2901ProjectionD11Device11_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem upper2901ProjectionD11Band61 : schedule 2901 3100 11 61 89 36500000000000000 ⟨3773764729338866,60267113653722970,268668811130651⟩ 0 1 upper2901ProjectionD11Device22 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper2901ProjectionD11Device22_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper2901ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper2901ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop7 : b ≤ 7
      · refine ⟨upper2901ProjectionD11Device9, 89, 2, 7, by omega, by omega, upper2901ProjectionD11Device9_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop14 : b ≤ 14
        · refine ⟨upper2901ProjectionD11Device23, 89, 8, 14, by omega, by omega, upper2901ProjectionD11Device23_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop30 : b ≤ 30
          · refine ⟨upper2901ProjectionD11Device24, 89, 15, 30, by omega, by omega, upper2901ProjectionD11Device24_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop65 : b ≤ 65
            · refine ⟨upper2901ProjectionD11Device25, 89, 31, 65, by omega, by omega, upper2901ProjectionD11Device25_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              refine ⟨upper2901ProjectionD11Device26, 89, 66, 89, by omega, by omega, upper2901ProjectionD11Device26_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
  ·
    by_cases hstop29 : b ≤ 29
    · refine ⟨upper2901ProjectionD11Device27, 89, 1, 29, by omega, by omega, upper2901ProjectionD11Device27_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper2901ProjectionD11Device28, 89, 30, 89, by omega, by omega, upper2901ProjectionD11Device28_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop83 : b ≤ 83
    · refine ⟨upper2901ProjectionD11Device29, 89, 1, 83, by omega, by omega, upper2901ProjectionD11Device29_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper2901ProjectionD11Device26, 89, 84, 89, by omega, by omega, upper2901ProjectionD11Device26_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨upper2901ProjectionD11Device30, 89, 1, 89, by omega, by omega, upper2901ProjectionD11Device30_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem upper2901ProjectionD11Band90 : schedule 2901 3100 11 90 140 36500000000000000 ⟨4064054323903394,58571991956216193,259629950504853⟩ 0 1 upper2901ProjectionD11Device31 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper2901ProjectionD11Device31_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper2901ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper2901ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop7 : b ≤ 7
      · refine ⟨upper2901ProjectionD11Device9, 89, 2, 7, by omega, by omega, upper2901ProjectionD11Device9_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop17 : b ≤ 17
        · refine ⟨upper2901ProjectionD11Device32, 89, 8, 17, by omega, by omega, upper2901ProjectionD11Device32_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop40 : b ≤ 40
          · refine ⟨upper2901ProjectionD11Device33, 89, 18, 40, by omega, by omega, upper2901ProjectionD11Device33_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop90 : b ≤ 90
            · refine ⟨upper2901ProjectionD11Device34, 89, 41, 90, by omega, by omega, upper2901ProjectionD11Device34_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              refine ⟨upper2901ProjectionD11Device35, 89, 91, 140, by omega, by omega, upper2901ProjectionD11Device35_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
  ·
    by_cases hstop43 : b ≤ 43
    · refine ⟨upper2901ProjectionD11Device36, 89, 1, 43, by omega, by omega, upper2901ProjectionD11Device36_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper2901ProjectionD11Device34, 89, 44, 140, by omega, by omega, upper2901ProjectionD11Device34_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop103 : b ≤ 103
    · refine ⟨upper2901ProjectionD11Device37, 89, 1, 103, by omega, by omega, upper2901ProjectionD11Device37_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper2901ProjectionD11Device35, 89, 104, 140, by omega, by omega, upper2901ProjectionD11Device35_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨upper2901ProjectionD11Device38, 89, 1, 140, by omega, by omega, upper2901ProjectionD11Device38_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem upper2901ProjectionD11Band141 : schedule 2901 3100 11 141 235 36500000000000000 ⟨3773764729338866,47955409650089801,313274191374220⟩ 0 1 upper2901ProjectionD11Device39 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper2901ProjectionD11Device39_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper2901ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper2901ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop5 : b ≤ 5
      · refine ⟨upper2901ProjectionD11Device2, 89, 2, 5, by omega, by omega, upper2901ProjectionD11Device2_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop14 : b ≤ 14
        · refine ⟨upper2901ProjectionD11Device40, 89, 6, 14, by omega, by omega, upper2901ProjectionD11Device40_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop38 : b ≤ 38
          · refine ⟨upper2901ProjectionD11Device41, 89, 15, 38, by omega, by omega, upper2901ProjectionD11Device41_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop91 : b ≤ 91
            · refine ⟨upper2901ProjectionD11Device42, 89, 39, 91, by omega, by omega, upper2901ProjectionD11Device42_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop173 : b ≤ 173
              · refine ⟨upper2901ProjectionD11Device43, 89, 92, 173, by omega, by omega, upper2901ProjectionD11Device43_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                refine ⟨upper2901ProjectionD11Device44, 89, 174, 235, by omega, by omega, upper2901ProjectionD11Device44_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
  ·
    by_cases hstop47 : b ≤ 47
    · refine ⟨upper2901ProjectionD11Device45, 89, 1, 47, by omega, by omega, upper2901ProjectionD11Device45_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper2901ProjectionD11Device46, 89, 48, 235, by omega, by omega, upper2901ProjectionD11Device46_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop104 : b ≤ 104
    · refine ⟨upper2901ProjectionD11Device47, 89, 1, 104, by omega, by omega, upper2901ProjectionD11Device47_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper2901ProjectionD11Device43, 89, 105, 235, by omega, by omega, upper2901ProjectionD11Device43_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨upper2901ProjectionD11Device48, 89, 1, 235, by omega, by omega, upper2901ProjectionD11Device48_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem upper2901ProjectionD11Band236 : schedule 2901 3100 11 236 355 36500000000000000 ⟨3530091651727610,35639607607929506,364397615060542⟩ 0 1 upper2901ProjectionD11Device49 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper2901ProjectionD11Device49_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper2901ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper2901ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop3 : b ≤ 3
      · refine ⟨upper2901ProjectionD11Device2, 89, 2, 3, by omega, by omega, upper2901ProjectionD11Device2_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop4 : b ≤ 4
        · refine ⟨upper2901ProjectionD11Device50, 90, 4, 4, by omega, by omega, upper2901ProjectionD11Device50_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop10 : b ≤ 10
          · refine ⟨upper2901ProjectionD11Device51, 89, 5, 10, by omega, by omega, upper2901ProjectionD11Device51_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop28 : b ≤ 28
            · refine ⟨upper2901ProjectionD11Device52, 89, 11, 28, by omega, by omega, upper2901ProjectionD11Device52_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop72 : b ≤ 72
              · refine ⟨upper2901ProjectionD11Device53, 89, 29, 72, by omega, by omega, upper2901ProjectionD11Device53_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop131 : b ≤ 131
                · refine ⟨upper2901ProjectionD11Device54, 89, 73, 131, by omega, by omega, upper2901ProjectionD11Device54_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  refine ⟨upper2901ProjectionD11Device55, 89, 132, 355, by omega, by omega, upper2901ProjectionD11Device55_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
  ·
    by_cases hstop46 : b ≤ 46
    · refine ⟨upper2901ProjectionD11Device56, 89, 1, 46, by omega, by omega, upper2901ProjectionD11Device56_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop244 : b ≤ 244
      · refine ⟨upper2901ProjectionD11Device57, 89, 47, 244, by omega, by omega, upper2901ProjectionD11Device57_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨upper2901ProjectionD11Device55, 89, 245, 355, by omega, by omega, upper2901ProjectionD11Device55_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop112 : b ≤ 112
    · refine ⟨upper2901ProjectionD11Device58, 89, 1, 112, by omega, by omega, upper2901ProjectionD11Device58_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper2901ProjectionD11Device54, 89, 113, 355, by omega, by omega, upper2901ProjectionD11Device54_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop217 : b ≤ 217
    · refine ⟨upper2901ProjectionD11Device59, 89, 1, 217, by omega, by omega, upper2901ProjectionD11Device59_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper2901ProjectionD11Device54, 89, 218, 355, by omega, by omega, upper2901ProjectionD11Device54_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel

private theorem upper2901ProjectionD11Band356 : schedule 2901 3100 11 356 490 36500000000000000 ⟨3673937195772474,12843029051498527,431811079178175⟩ 24008170744711553 5 upper2901ProjectionD11Device60 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper2901ProjectionD11Device60_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop3 : b ≤ 3
    · refine ⟨upper2901ProjectionD11Device2, 89, 1, 3, by omega, by omega, upper2901ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop4 : b ≤ 4
      · refine ⟨upper2901ProjectionD11Device50, 90, 4, 4, by omega, by omega, upper2901ProjectionD11Device50_ok, by decide +kernel, ?_⟩
        rw [if_pos (by omega)]
        decide +kernel
      ·
        by_cases hstop5 : b ≤ 5
        · refine ⟨upper2901ProjectionD11Device61, 89, 5, 5, by omega, by omega, upper2901ProjectionD11Device61_ok, by decide +kernel, ?_⟩
          rw [if_pos (by omega)]
          decide +kernel
        ·
          by_cases hstop6 : b ≤ 6
          · refine ⟨upper2901ProjectionD11Device62, 89, 6, 6, by omega, by omega, upper2901ProjectionD11Device62_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop7 : b ≤ 7
            · refine ⟨upper2901ProjectionD11Device63, 89, 7, 7, by omega, by omega, upper2901ProjectionD11Device63_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop9 : b ≤ 9
              · refine ⟨upper2901ProjectionD11Device64, 89, 8, 9, by omega, by omega, upper2901ProjectionD11Device64_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop13 : b ≤ 13
                · refine ⟨upper2901ProjectionD11Device65, 89, 10, 13, by omega, by omega, upper2901ProjectionD11Device65_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  by_cases hstop19 : b ≤ 19
                  · refine ⟨upper2901ProjectionD11Device66, 89, 14, 19, by omega, by omega, upper2901ProjectionD11Device66_ok, by decide +kernel, ?_⟩
                    rw [if_neg (by omega)]
                    decide +kernel
                  ·
                    by_cases hstop29 : b ≤ 29
                    · refine ⟨upper2901ProjectionD11Device67, 89, 20, 29, by omega, by omega, upper2901ProjectionD11Device67_ok, by decide +kernel, ?_⟩
                      rw [if_neg (by omega)]
                      decide +kernel
                    ·
                      by_cases hstop44 : b ≤ 44
                      · refine ⟨upper2901ProjectionD11Device68, 89, 30, 44, by omega, by omega, upper2901ProjectionD11Device68_ok, by decide +kernel, ?_⟩
                        rw [if_neg (by omega)]
                        decide +kernel
                      ·
                        by_cases hstop66 : b ≤ 66
                        · refine ⟨upper2901ProjectionD11Device69, 89, 45, 66, by omega, by omega, upper2901ProjectionD11Device69_ok, by decide +kernel, ?_⟩
                          rw [if_neg (by omega)]
                          decide +kernel
                        ·
                          by_cases hstop105 : b ≤ 105
                          · refine ⟨upper2901ProjectionD11Device70, 89, 67, 105, by omega, by omega, upper2901ProjectionD11Device70_ok, by decide +kernel, ?_⟩
                            rw [if_neg (by omega)]
                            decide +kernel
                          ·
                            by_cases hstop348 : b ≤ 348
                            · refine ⟨upper2901ProjectionD11Device71, 89, 106, 348, by omega, by omega, upper2901ProjectionD11Device71_ok, by decide +kernel, ?_⟩
                              rw [if_neg (by omega)]
                              decide +kernel
                            ·
                              refine ⟨upper2901ProjectionD11Device72, 89, 349, 490, by omega, by omega, upper2901ProjectionD11Device72_ok, by decide +kernel, ?_⟩
                              rw [if_neg (by omega)]
                              decide +kernel
  ·
    by_cases hstop15 : b ≤ 15
    · refine ⟨upper2901ProjectionD11Device60, 89, 1, 15, by omega, by omega, upper2901ProjectionD11Device60_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop41 : b ≤ 41
      · refine ⟨upper2901ProjectionD11Device73, 89, 16, 41, by omega, by omega, upper2901ProjectionD11Device73_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop124 : b ≤ 124
        · refine ⟨upper2901ProjectionD11Device69, 89, 42, 124, by omega, by omega, upper2901ProjectionD11Device69_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          refine ⟨upper2901ProjectionD11Device71, 89, 125, 490, by omega, by omega, upper2901ProjectionD11Device71_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
  ·
    by_cases hstop52 : b ≤ 52
    · refine ⟨upper2901ProjectionD11Device74, 89, 1, 52, by omega, by omega, upper2901ProjectionD11Device74_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop184 : b ≤ 184
      · refine ⟨upper2901ProjectionD11Device75, 89, 53, 184, by omega, by omega, upper2901ProjectionD11Device75_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨upper2901ProjectionD11Device71, 89, 185, 490, by omega, by omega, upper2901ProjectionD11Device71_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop99 : b ≤ 99
    · refine ⟨upper2901ProjectionD11Device76, 89, 1, 99, by omega, by omega, upper2901ProjectionD11Device76_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper2901ProjectionD11Device71, 89, 100, 490, by omega, by omega, upper2901ProjectionD11Device71_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel

theorem projected2901_11_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2901 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3100)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 36500000000000000 := by
  by_cases hcut37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh upper2901ProjectionD11Band1 hp ha hpos (by omega) (by omega) hs hz
  ·
    by_cases hcut60 : a ≤ 60
    · exact schedule_count hlo hhi hl hh upper2901ProjectionD11Band38 hp ha hpos (by omega) (by omega) hs hz
    ·
      by_cases hcut89 : a ≤ 89
      · exact schedule_count hlo hhi hl hh upper2901ProjectionD11Band61 hp ha hpos (by omega) (by omega) hs hz
      ·
        by_cases hcut140 : a ≤ 140
        · exact schedule_count hlo hhi hl hh upper2901ProjectionD11Band90 hp ha hpos (by omega) (by omega) hs hz
        ·
          by_cases hcut235 : a ≤ 235
          · exact schedule_count hlo hhi hl hh upper2901ProjectionD11Band141 hp ha hpos (by omega) (by omega) hs hz
          ·
            by_cases hcut355 : a ≤ 355
            · exact schedule_count hlo hhi hl hh upper2901ProjectionD11Band236 hp ha hpos (by omega) (by omega) hs hz
            ·
              exact schedule_count hlo hhi hl hh upper2901ProjectionD11Band356 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected2901_11_7045

end Koala7039.Projection
