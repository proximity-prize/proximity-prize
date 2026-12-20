import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.Upper3101ProjectionD11Rows7045PartBundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem upper3101ProjectionD11Band1 : schedule 3101 3200 11 1 37 36500000000000000 ⟨3787236362492841,65451779239830976,10800000000000⟩ 0 1 upper3101ProjectionD11Device1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper3101ProjectionD11Device1_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper3101ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper3101ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop10 : b ≤ 10
      · refine ⟨upper3101ProjectionD11Device3, 89, 2, 10, by omega, by omega, upper3101ProjectionD11Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop13 : b ≤ 13
        · refine ⟨upper3101ProjectionD11Device4, 89, 11, 13, by omega, by omega, upper3101ProjectionD11Device4_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop19 : b ≤ 19
          · refine ⟨upper3101ProjectionD11Device5, 89, 14, 19, by omega, by omega, upper3101ProjectionD11Device5_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop28 : b ≤ 28
            · refine ⟨upper3101ProjectionD11Device6, 89, 20, 28, by omega, by omega, upper3101ProjectionD11Device6_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              refine ⟨upper3101ProjectionD11Device7, 89, 29, 37, by omega, by omega, upper3101ProjectionD11Device7_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
  ·
    by_cases hstop19 : b ≤ 19
    · refine ⟨upper3101ProjectionD11Device3, 89, 1, 19, by omega, by omega, upper3101ProjectionD11Device3_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper3101ProjectionD11Device6, 89, 20, 37, by omega, by omega, upper3101ProjectionD11Device6_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨upper3101ProjectionD11Device8, 89, 1, 37, by omega, by omega, upper3101ProjectionD11Device8_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel
  ·
    refine ⟨upper3101ProjectionD11Device9, 89, 1, 37, by omega, by omega, upper3101ProjectionD11Device9_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem upper3101ProjectionD11Band38 : schedule 3101 3200 11 38 60 36500000000000000 ⟨3787236362492841,64858332820069620,76738491084597⟩ 0 1 upper3101ProjectionD11Device1 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper3101ProjectionD11Device1_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper3101ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper3101ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop10 : b ≤ 10
      · refine ⟨upper3101ProjectionD11Device3, 89, 2, 10, by omega, by omega, upper3101ProjectionD11Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop13 : b ≤ 13
        · refine ⟨upper3101ProjectionD11Device4, 89, 11, 13, by omega, by omega, upper3101ProjectionD11Device4_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop19 : b ≤ 19
          · refine ⟨upper3101ProjectionD11Device5, 89, 14, 19, by omega, by omega, upper3101ProjectionD11Device5_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop29 : b ≤ 29
            · refine ⟨upper3101ProjectionD11Device6, 89, 20, 29, by omega, by omega, upper3101ProjectionD11Device6_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop43 : b ≤ 43
              · refine ⟨upper3101ProjectionD11Device10, 89, 30, 43, by omega, by omega, upper3101ProjectionD11Device10_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop54 : b ≤ 54
                · refine ⟨upper3101ProjectionD11Device11, 89, 44, 54, by omega, by omega, upper3101ProjectionD11Device11_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  refine ⟨upper3101ProjectionD11Device12, 89, 55, 60, by omega, by omega, upper3101ProjectionD11Device12_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
  ·
    by_cases hstop19 : b ≤ 19
    · refine ⟨upper3101ProjectionD11Device3, 89, 1, 19, by omega, by omega, upper3101ProjectionD11Device3_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop57 : b ≤ 57
      · refine ⟨upper3101ProjectionD11Device6, 89, 20, 57, by omega, by omega, upper3101ProjectionD11Device6_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨upper3101ProjectionD11Device12, 89, 58, 60, by omega, by omega, upper3101ProjectionD11Device12_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop57 : b ≤ 57
    · refine ⟨upper3101ProjectionD11Device13, 89, 1, 57, by omega, by omega, upper3101ProjectionD11Device13_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper3101ProjectionD11Device12, 89, 58, 60, by omega, by omega, upper3101ProjectionD11Device12_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨upper3101ProjectionD11Device9, 89, 1, 60, by omega, by omega, upper3101ProjectionD11Device9_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem upper3101ProjectionD11Band61 : schedule 3101 3200 11 61 89 36500000000000000 ⟨4137906396056993,57993564591663577,304542936602883⟩ 0 1 upper3101ProjectionD11Device14 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper3101ProjectionD11Device14_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper3101ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper3101ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop9 : b ≤ 9
      · refine ⟨upper3101ProjectionD11Device3, 89, 2, 9, by omega, by omega, upper3101ProjectionD11Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop18 : b ≤ 18
        · refine ⟨upper3101ProjectionD11Device15, 89, 10, 18, by omega, by omega, upper3101ProjectionD11Device15_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop49 : b ≤ 49
          · refine ⟨upper3101ProjectionD11Device16, 89, 19, 49, by omega, by omega, upper3101ProjectionD11Device16_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            refine ⟨upper3101ProjectionD11Device17, 89, 50, 89, by omega, by omega, upper3101ProjectionD11Device17_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
  ·
    by_cases hstop37 : b ≤ 37
    · refine ⟨upper3101ProjectionD11Device18, 89, 1, 37, by omega, by omega, upper3101ProjectionD11Device18_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper3101ProjectionD11Device17, 89, 38, 89, by omega, by omega, upper3101ProjectionD11Device17_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨upper3101ProjectionD11Device19, 89, 1, 89, by omega, by omega, upper3101ProjectionD11Device19_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel
  ·
    refine ⟨upper3101ProjectionD11Device20, 89, 1, 89, by omega, by omega, upper3101ProjectionD11Device20_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem upper3101ProjectionD11Band90 : schedule 3101 3200 11 90 140 36500000000000000 ⟨4383375419551900,55625830704306612,329819730267972⟩ 0 1 upper3101ProjectionD11Device21 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper3101ProjectionD11Device21_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper3101ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper3101ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop9 : b ≤ 9
      · refine ⟨upper3101ProjectionD11Device22, 89, 2, 9, by omega, by omega, upper3101ProjectionD11Device22_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop24 : b ≤ 24
        · refine ⟨upper3101ProjectionD11Device23, 89, 10, 24, by omega, by omega, upper3101ProjectionD11Device23_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop72 : b ≤ 72
          · refine ⟨upper3101ProjectionD11Device24, 89, 25, 72, by omega, by omega, upper3101ProjectionD11Device24_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            refine ⟨upper3101ProjectionD11Device25, 89, 73, 140, by omega, by omega, upper3101ProjectionD11Device25_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
  ·
    by_cases hstop52 : b ≤ 52
    · refine ⟨upper3101ProjectionD11Device26, 89, 1, 52, by omega, by omega, upper3101ProjectionD11Device26_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper3101ProjectionD11Device24, 89, 53, 140, by omega, by omega, upper3101ProjectionD11Device24_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨upper3101ProjectionD11Device27, 89, 1, 140, by omega, by omega, upper3101ProjectionD11Device27_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel
  ·
    refine ⟨upper3101ProjectionD11Device28, 89, 1, 140, by omega, by omega, upper3101ProjectionD11Device28_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem upper3101ProjectionD11Band141 : schedule 3101 3200 11 141 235 36500000000000000 ⟨3927504375918502,44749078382500450,282097757649243⟩ 0 1 upper3101ProjectionD11Device29 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper3101ProjectionD11Device29_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper3101ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper3101ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop6 : b ≤ 6
      · refine ⟨upper3101ProjectionD11Device3, 89, 2, 6, by omega, by omega, upper3101ProjectionD11Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop17 : b ≤ 17
        · refine ⟨upper3101ProjectionD11Device30, 89, 7, 17, by omega, by omega, upper3101ProjectionD11Device30_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop55 : b ≤ 55
          · refine ⟨upper3101ProjectionD11Device31, 89, 18, 55, by omega, by omega, upper3101ProjectionD11Device31_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop128 : b ≤ 128
            · refine ⟨upper3101ProjectionD11Device32, 89, 56, 128, by omega, by omega, upper3101ProjectionD11Device32_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              refine ⟨upper3101ProjectionD11Device33, 89, 129, 235, by omega, by omega, upper3101ProjectionD11Device33_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
  ·
    by_cases hstop50 : b ≤ 50
    · refine ⟨upper3101ProjectionD11Device34, 89, 1, 50, by omega, by omega, upper3101ProjectionD11Device34_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper3101ProjectionD11Device32, 89, 51, 235, by omega, by omega, upper3101ProjectionD11Device32_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop109 : b ≤ 109
    · refine ⟨upper3101ProjectionD11Device35, 89, 1, 109, by omega, by omega, upper3101ProjectionD11Device35_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper3101ProjectionD11Device32, 89, 110, 235, by omega, by omega, upper3101ProjectionD11Device32_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨upper3101ProjectionD11Device36, 89, 1, 235, by omega, by omega, upper3101ProjectionD11Device36_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem upper3101ProjectionD11Band236 : schedule 3101 3200 11 236 355 36500000000000000 ⟨3603380448036936,42831565275763048,314690171106471⟩ 0 1 upper3101ProjectionD11Device37 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper3101ProjectionD11Device37_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper3101ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper3101ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop5 : b ≤ 5
      · refine ⟨upper3101ProjectionD11Device3, 89, 2, 5, by omega, by omega, upper3101ProjectionD11Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop19 : b ≤ 19
        · refine ⟨upper3101ProjectionD11Device38, 89, 6, 19, by omega, by omega, upper3101ProjectionD11Device38_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop78 : b ≤ 78
          · refine ⟨upper3101ProjectionD11Device39, 89, 20, 78, by omega, by omega, upper3101ProjectionD11Device39_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop293 : b ≤ 293
            · refine ⟨upper3101ProjectionD11Device40, 89, 79, 293, by omega, by omega, upper3101ProjectionD11Device40_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              refine ⟨upper3101ProjectionD11Device41, 89, 294, 355, by omega, by omega, upper3101ProjectionD11Device41_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
  ·
    by_cases hstop59 : b ≤ 59
    · refine ⟨upper3101ProjectionD11Device42, 89, 1, 59, by omega, by omega, upper3101ProjectionD11Device42_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper3101ProjectionD11Device43, 89, 60, 355, by omega, by omega, upper3101ProjectionD11Device43_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop138 : b ≤ 138
    · refine ⟨upper3101ProjectionD11Device44, 89, 1, 138, by omega, by omega, upper3101ProjectionD11Device44_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper3101ProjectionD11Device43, 89, 139, 355, by omega, by omega, upper3101ProjectionD11Device43_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨upper3101ProjectionD11Device45, 89, 1, 355, by omega, by omega, upper3101ProjectionD11Device45_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem upper3101ProjectionD11Band356 : schedule 3101 3200 11 356 490 36500000000000000 ⟨3115938621505895,36930572673352679,295062967893425⟩ 0 1 upper3101ProjectionD11Device46 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, upper3101ProjectionD11Device46_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨upper3101ProjectionD11Device2, 89, 1, 1, by omega, by omega, upper3101ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop3 : b ≤ 3
      · refine ⟨upper3101ProjectionD11Device2, 89, 2, 3, by omega, by omega, upper3101ProjectionD11Device2_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop4 : b ≤ 4
        · refine ⟨upper3101ProjectionD11Device47, 90, 4, 4, by omega, by omega, upper3101ProjectionD11Device47_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop13 : b ≤ 13
          · refine ⟨upper3101ProjectionD11Device48, 89, 5, 13, by omega, by omega, upper3101ProjectionD11Device48_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop52 : b ≤ 52
            · refine ⟨upper3101ProjectionD11Device49, 89, 14, 52, by omega, by omega, upper3101ProjectionD11Device49_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop169 : b ≤ 169
              · refine ⟨upper3101ProjectionD11Device50, 89, 53, 169, by omega, by omega, upper3101ProjectionD11Device50_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop336 : b ≤ 336
                · refine ⟨upper3101ProjectionD11Device51, 89, 170, 336, by omega, by omega, upper3101ProjectionD11Device51_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  refine ⟨upper3101ProjectionD11Device52, 89, 337, 490, by omega, by omega, upper3101ProjectionD11Device52_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
  ·
    by_cases hstop51 : b ≤ 51
    · refine ⟨upper3101ProjectionD11Device53, 89, 1, 51, by omega, by omega, upper3101ProjectionD11Device53_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop319 : b ≤ 319
      · refine ⟨upper3101ProjectionD11Device50, 89, 52, 319, by omega, by omega, upper3101ProjectionD11Device50_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨upper3101ProjectionD11Device51, 89, 320, 490, by omega, by omega, upper3101ProjectionD11Device51_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop189 : b ≤ 189
    · refine ⟨upper3101ProjectionD11Device54, 89, 1, 189, by omega, by omega, upper3101ProjectionD11Device54_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper3101ProjectionD11Device51, 89, 190, 490, by omega, by omega, upper3101ProjectionD11Device51_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop313 : b ≤ 313
    · refine ⟨upper3101ProjectionD11Device55, 89, 1, 313, by omega, by omega, upper3101ProjectionD11Device55_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨upper3101ProjectionD11Device50, 89, 314, 490, by omega, by omega, upper3101ProjectionD11Device50_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel

theorem projected3101_11_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 3101 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3200)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 36500000000000000 := by
  by_cases hcut37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh upper3101ProjectionD11Band1 hp ha hpos (by omega) (by omega) hs hz
  ·
    by_cases hcut60 : a ≤ 60
    · exact schedule_count hlo hhi hl hh upper3101ProjectionD11Band38 hp ha hpos (by omega) (by omega) hs hz
    ·
      by_cases hcut89 : a ≤ 89
      · exact schedule_count hlo hhi hl hh upper3101ProjectionD11Band61 hp ha hpos (by omega) (by omega) hs hz
      ·
        by_cases hcut140 : a ≤ 140
        · exact schedule_count hlo hhi hl hh upper3101ProjectionD11Band90 hp ha hpos (by omega) (by omega) hs hz
        ·
          by_cases hcut235 : a ≤ 235
          · exact schedule_count hlo hhi hl hh upper3101ProjectionD11Band141 hp ha hpos (by omega) (by omega) hs hz
          ·
            by_cases hcut355 : a ≤ 355
            · exact schedule_count hlo hhi hl hh upper3101ProjectionD11Band236 hp ha hpos (by omega) (by omega) hs hz
            ·
              exact schedule_count hlo hhi hl hh upper3101ProjectionD11Band356 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected3101_11_7045

end Koala7039.Projection
