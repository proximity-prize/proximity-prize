import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.W16ProjectionD9Rows7045PartBundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w16ProjectionD9Band1 : schedule 2601 2750 9 1 37 36000000000000000 ⟨4682053976770400,67311360770243434,301611873349285⟩ 0 1 w16ProjectionD9Device1 90 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w16ProjectionD9Device1_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w16ProjectionD9Device2, 90, 1, 1, by omega, by omega, w16ProjectionD9Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop9 : b ≤ 9
      · refine ⟨w16ProjectionD9Device3, 89, 2, 9, by omega, by omega, w16ProjectionD9Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop10 : b ≤ 10
        · refine ⟨w16ProjectionD9Device4, 89, 10, 10, by omega, by omega, w16ProjectionD9Device4_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop13 : b ≤ 13
          · refine ⟨w16ProjectionD9Device5, 89, 11, 13, by omega, by omega, w16ProjectionD9Device5_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop17 : b ≤ 17
            · refine ⟨w16ProjectionD9Device6, 89, 14, 17, by omega, by omega, w16ProjectionD9Device6_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop24 : b ≤ 24
              · refine ⟨w16ProjectionD9Device7, 89, 18, 24, by omega, by omega, w16ProjectionD9Device7_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop33 : b ≤ 33
                · refine ⟨w16ProjectionD9Device8, 89, 25, 33, by omega, by omega, w16ProjectionD9Device8_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  refine ⟨w16ProjectionD9Device9, 89, 34, 37, by omega, by omega, w16ProjectionD9Device9_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
  ·
    by_cases hstop18 : b ≤ 18
    · refine ⟨w16ProjectionD9Device3, 89, 1, 18, by omega, by omega, w16ProjectionD9Device3_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w16ProjectionD9Device10, 89, 19, 37, by omega, by omega, w16ProjectionD9Device10_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w16ProjectionD9Device11, 89, 1, 37, by omega, by omega, w16ProjectionD9Device11_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel
  ·
    refine ⟨w16ProjectionD9Device12, 89, 1, 37, by omega, by omega, w16ProjectionD9Device12_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w16ProjectionD9Band38 : schedule 2601 2750 9 38 60 36000000000000000 ⟨4900196034500652,64242366894803999,311444651924584⟩ 1040520718791930 1 w16ProjectionD9Device13 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w16ProjectionD9Device13_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w16ProjectionD9Device2, 90, 1, 1, by omega, by omega, w16ProjectionD9Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop9 : b ≤ 9
      · refine ⟨w16ProjectionD9Device14, 89, 2, 9, by omega, by omega, w16ProjectionD9Device14_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop10 : b ≤ 10
        · refine ⟨w16ProjectionD9Device4, 89, 10, 10, by omega, by omega, w16ProjectionD9Device4_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop12 : b ≤ 12
          · refine ⟨w16ProjectionD9Device5, 89, 11, 12, by omega, by omega, w16ProjectionD9Device5_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop16 : b ≤ 16
            · refine ⟨w16ProjectionD9Device15, 89, 13, 16, by omega, by omega, w16ProjectionD9Device15_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop21 : b ≤ 21
              · refine ⟨w16ProjectionD9Device16, 89, 17, 21, by omega, by omega, w16ProjectionD9Device16_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop28 : b ≤ 28
                · refine ⟨w16ProjectionD9Device17, 89, 22, 28, by omega, by omega, w16ProjectionD9Device17_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  by_cases hstop37 : b ≤ 37
                  · refine ⟨w16ProjectionD9Device18, 89, 29, 37, by omega, by omega, w16ProjectionD9Device18_ok, by decide +kernel, ?_⟩
                    rw [if_neg (by omega)]
                    decide +kernel
                  ·
                    by_cases hstop47 : b ≤ 47
                    · refine ⟨w16ProjectionD9Device19, 89, 38, 47, by omega, by omega, w16ProjectionD9Device19_ok, by decide +kernel, ?_⟩
                      rw [if_neg (by omega)]
                      decide +kernel
                    ·
                      by_cases hstop53 : b ≤ 53
                      · refine ⟨w16ProjectionD9Device20, 89, 48, 53, by omega, by omega, w16ProjectionD9Device20_ok, by decide +kernel, ?_⟩
                        rw [if_neg (by omega)]
                        decide +kernel
                      ·
                        refine ⟨w16ProjectionD9Device21, 89, 54, 60, by omega, by omega, w16ProjectionD9Device21_ok, by decide +kernel, ?_⟩
                        rw [if_neg (by omega)]
                        decide +kernel
  ·
    by_cases hstop17 : b ≤ 17
    · refine ⟨w16ProjectionD9Device3, 89, 1, 17, by omega, by omega, w16ProjectionD9Device3_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop46 : b ≤ 46
      · refine ⟨w16ProjectionD9Device7, 89, 18, 46, by omega, by omega, w16ProjectionD9Device7_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨w16ProjectionD9Device9, 89, 47, 60, by omega, by omega, w16ProjectionD9Device9_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop57 : b ≤ 57
    · refine ⟨w16ProjectionD9Device22, 89, 1, 57, by omega, by omega, w16ProjectionD9Device22_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w16ProjectionD9Device9, 89, 58, 60, by omega, by omega, w16ProjectionD9Device9_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w16ProjectionD9Device12, 89, 1, 60, by omega, by omega, w16ProjectionD9Device12_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w16ProjectionD9Band61 : schedule 2601 2750 9 61 89 36000000000000000 ⟨4148966622465736,36569310250928794,1313879883319204⟩ 26255016798952228 8 w16ProjectionD9Device23 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w16ProjectionD9Device23_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop8 : b ≤ 8
    · refine ⟨w16ProjectionD9Device3, 89, 1, 8, by omega, by omega, w16ProjectionD9Device3_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop15 : b ≤ 15
      · refine ⟨w16ProjectionD9Device24, 89, 9, 15, by omega, by omega, w16ProjectionD9Device24_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop53 : b ≤ 53
        · refine ⟨w16ProjectionD9Device25, 89, 16, 53, by omega, by omega, w16ProjectionD9Device25_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          refine ⟨w16ProjectionD9Device26, 89, 54, 89, by omega, by omega, w16ProjectionD9Device26_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
  ·
    by_cases hstop21 : b ≤ 21
    · refine ⟨w16ProjectionD9Device23, 89, 1, 21, by omega, by omega, w16ProjectionD9Device23_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w16ProjectionD9Device27, 89, 22, 89, by omega, by omega, w16ProjectionD9Device27_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w16ProjectionD9Device28, 89, 1, 89, by omega, by omega, w16ProjectionD9Device28_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel
  ·
    refine ⟨w16ProjectionD9Device29, 89, 1, 89, by omega, by omega, w16ProjectionD9Device29_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w16ProjectionD9Band90 : schedule 2601 2750 9 90 140 36000000000000000 ⟨4148966622465736,59989684279909157,353634502131713⟩ 0 1 w16ProjectionD9Device30 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w16ProjectionD9Device30_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w16ProjectionD9Device2, 90, 1, 1, by omega, by omega, w16ProjectionD9Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop7 : b ≤ 7
      · refine ⟨w16ProjectionD9Device3, 89, 2, 7, by omega, by omega, w16ProjectionD9Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop21 : b ≤ 21
        · refine ⟨w16ProjectionD9Device31, 89, 8, 21, by omega, by omega, w16ProjectionD9Device31_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop52 : b ≤ 52
          · refine ⟨w16ProjectionD9Device32, 89, 22, 52, by omega, by omega, w16ProjectionD9Device32_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop97 : b ≤ 97
            · refine ⟨w16ProjectionD9Device33, 89, 53, 97, by omega, by omega, w16ProjectionD9Device33_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              refine ⟨w16ProjectionD9Device34, 89, 98, 140, by omega, by omega, w16ProjectionD9Device34_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
  ·
    by_cases hstop38 : b ≤ 38
    · refine ⟨w16ProjectionD9Device35, 89, 1, 38, by omega, by omega, w16ProjectionD9Device35_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w16ProjectionD9Device36, 89, 39, 140, by omega, by omega, w16ProjectionD9Device36_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop118 : b ≤ 118
    · refine ⟨w16ProjectionD9Device37, 89, 1, 118, by omega, by omega, w16ProjectionD9Device37_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w16ProjectionD9Device38, 89, 119, 140, by omega, by omega, w16ProjectionD9Device38_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w16ProjectionD9Device39, 89, 1, 140, by omega, by omega, w16ProjectionD9Device39_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w16ProjectionD9Band141 : schedule 2601 2750 9 141 235 36000000000000000 ⟨4087293419841108,25696342916540641,658356267123114⟩ 33016917422600740 6 w16ProjectionD9Device40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w16ProjectionD9Device40_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop6 : b ≤ 6
    · refine ⟨w16ProjectionD9Device3, 89, 1, 6, by omega, by omega, w16ProjectionD9Device3_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop11 : b ≤ 11
      · refine ⟨w16ProjectionD9Device41, 89, 7, 11, by omega, by omega, w16ProjectionD9Device41_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop18 : b ≤ 18
        · refine ⟨w16ProjectionD9Device42, 89, 12, 18, by omega, by omega, w16ProjectionD9Device42_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop36 : b ≤ 36
          · refine ⟨w16ProjectionD9Device43, 89, 19, 36, by omega, by omega, w16ProjectionD9Device43_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop85 : b ≤ 85
            · refine ⟨w16ProjectionD9Device44, 89, 37, 85, by omega, by omega, w16ProjectionD9Device44_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              refine ⟨w16ProjectionD9Device45, 89, 86, 235, by omega, by omega, w16ProjectionD9Device45_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
  ·
    by_cases hstop24 : b ≤ 24
    · refine ⟨w16ProjectionD9Device40, 89, 1, 24, by omega, by omega, w16ProjectionD9Device40_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop72 : b ≤ 72
      · refine ⟨w16ProjectionD9Device46, 89, 25, 72, by omega, by omega, w16ProjectionD9Device46_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨w16ProjectionD9Device47, 89, 73, 235, by omega, by omega, w16ProjectionD9Device47_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop81 : b ≤ 81
    · refine ⟨w16ProjectionD9Device48, 89, 1, 81, by omega, by omega, w16ProjectionD9Device48_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w16ProjectionD9Device47, 89, 82, 235, by omega, by omega, w16ProjectionD9Device47_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop125 : b ≤ 125
    · refine ⟨w16ProjectionD9Device49, 89, 1, 125, by omega, by omega, w16ProjectionD9Device49_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w16ProjectionD9Device44, 89, 126, 235, by omega, by omega, w16ProjectionD9Device44_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel

private theorem w16ProjectionD9Band236 : schedule 2601 2750 9 236 355 36000000000000000 ⟨3977444655611279,19978928880004635,516976120697891⟩ 28941202486832425 5 w16ProjectionD9Device50 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w16ProjectionD9Device50_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop5 : b ≤ 5
    · refine ⟨w16ProjectionD9Device51, 89, 1, 5, by omega, by omega, w16ProjectionD9Device51_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop7 : b ≤ 7
      · refine ⟨w16ProjectionD9Device52, 89, 6, 7, by omega, by omega, w16ProjectionD9Device52_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop12 : b ≤ 12
        · refine ⟨w16ProjectionD9Device53, 89, 8, 12, by omega, by omega, w16ProjectionD9Device53_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop19 : b ≤ 19
          · refine ⟨w16ProjectionD9Device54, 89, 13, 19, by omega, by omega, w16ProjectionD9Device54_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop38 : b ≤ 38
            · refine ⟨w16ProjectionD9Device55, 89, 20, 38, by omega, by omega, w16ProjectionD9Device55_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop86 : b ≤ 86
              · refine ⟨w16ProjectionD9Device56, 89, 39, 86, by omega, by omega, w16ProjectionD9Device56_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop201 : b ≤ 201
                · refine ⟨w16ProjectionD9Device57, 89, 87, 201, by omega, by omega, w16ProjectionD9Device57_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  refine ⟨w16ProjectionD9Device58, 89, 202, 355, by omega, by omega, w16ProjectionD9Device58_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
  ·
    by_cases hstop21 : b ≤ 21
    · refine ⟨w16ProjectionD9Device59, 89, 1, 21, by omega, by omega, w16ProjectionD9Device59_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop76 : b ≤ 76
      · refine ⟨w16ProjectionD9Device60, 89, 22, 76, by omega, by omega, w16ProjectionD9Device60_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨w16ProjectionD9Device57, 89, 77, 355, by omega, by omega, w16ProjectionD9Device57_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop61 : b ≤ 61
    · refine ⟨w16ProjectionD9Device61, 89, 1, 61, by omega, by omega, w16ProjectionD9Device61_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop244 : b ≤ 244
      · refine ⟨w16ProjectionD9Device62, 89, 62, 244, by omega, by omega, w16ProjectionD9Device62_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨w16ProjectionD9Device57, 89, 245, 355, by omega, by omega, w16ProjectionD9Device57_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop126 : b ≤ 126
    · refine ⟨w16ProjectionD9Device63, 89, 1, 126, by omega, by omega, w16ProjectionD9Device63_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w16ProjectionD9Device57, 89, 127, 355, by omega, by omega, w16ProjectionD9Device57_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel

private theorem w16ProjectionD9Band356 : schedule 2601 2750 9 356 485 36000000000000000 ⟨3983491324795886,14352552806399130,437336051877279⟩ 22762451092386856 5 w16ProjectionD9Device64 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w16ProjectionD9Device64_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop3 : b ≤ 3
    · refine ⟨w16ProjectionD9Device51, 89, 1, 3, by omega, by omega, w16ProjectionD9Device51_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop4 : b ≤ 4
      · refine ⟨w16ProjectionD9Device65, 90, 4, 4, by omega, by omega, w16ProjectionD9Device65_ok, by decide +kernel, ?_⟩
        rw [if_pos (by omega)]
        decide +kernel
      ·
        by_cases hstop5 : b ≤ 5
        · refine ⟨w16ProjectionD9Device66, 89, 5, 5, by omega, by omega, w16ProjectionD9Device66_ok, by decide +kernel, ?_⟩
          rw [if_pos (by omega)]
          decide +kernel
        ·
          by_cases hstop6 : b ≤ 6
          · refine ⟨w16ProjectionD9Device67, 89, 6, 6, by omega, by omega, w16ProjectionD9Device67_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop8 : b ≤ 8
            · refine ⟨w16ProjectionD9Device68, 89, 7, 8, by omega, by omega, w16ProjectionD9Device68_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop11 : b ≤ 11
              · refine ⟨w16ProjectionD9Device69, 89, 9, 11, by omega, by omega, w16ProjectionD9Device69_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop16 : b ≤ 16
                · refine ⟨w16ProjectionD9Device70, 89, 12, 16, by omega, by omega, w16ProjectionD9Device70_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  by_cases hstop24 : b ≤ 24
                  · refine ⟨w16ProjectionD9Device71, 89, 17, 24, by omega, by omega, w16ProjectionD9Device71_ok, by decide +kernel, ?_⟩
                    rw [if_neg (by omega)]
                    decide +kernel
                  ·
                    by_cases hstop35 : b ≤ 35
                    · refine ⟨w16ProjectionD9Device72, 89, 25, 35, by omega, by omega, w16ProjectionD9Device72_ok, by decide +kernel, ?_⟩
                      rw [if_neg (by omega)]
                      decide +kernel
                    ·
                      by_cases hstop49 : b ≤ 49
                      · refine ⟨w16ProjectionD9Device73, 89, 36, 49, by omega, by omega, w16ProjectionD9Device73_ok, by decide +kernel, ?_⟩
                        rw [if_neg (by omega)]
                        decide +kernel
                      ·
                        by_cases hstop67 : b ≤ 67
                        · refine ⟨w16ProjectionD9Device74, 89, 50, 67, by omega, by omega, w16ProjectionD9Device74_ok, by decide +kernel, ?_⟩
                          rw [if_neg (by omega)]
                          decide +kernel
                        ·
                          by_cases hstop92 : b ≤ 92
                          · refine ⟨w16ProjectionD9Device75, 89, 68, 92, by omega, by omega, w16ProjectionD9Device75_ok, by decide +kernel, ?_⟩
                            rw [if_neg (by omega)]
                            decide +kernel
                          ·
                            by_cases hstop125 : b ≤ 125
                            · refine ⟨w16ProjectionD9Device76, 89, 93, 125, by omega, by omega, w16ProjectionD9Device76_ok, by decide +kernel, ?_⟩
                              rw [if_neg (by omega)]
                              decide +kernel
                            ·
                              by_cases hstop219 : b ≤ 219
                              · refine ⟨w16ProjectionD9Device77, 89, 126, 219, by omega, by omega, w16ProjectionD9Device77_ok, by decide +kernel, ?_⟩
                                rw [if_neg (by omega)]
                                decide +kernel
                              ·
                                refine ⟨w16ProjectionD9Device78, 89, 220, 485, by omega, by omega, w16ProjectionD9Device78_ok, by decide +kernel, ?_⟩
                                rw [if_neg (by omega)]
                                decide +kernel
  ·
    by_cases hstop16 : b ≤ 16
    · refine ⟨w16ProjectionD9Device64, 89, 1, 16, by omega, by omega, w16ProjectionD9Device64_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop47 : b ≤ 47
      · refine ⟨w16ProjectionD9Device71, 89, 17, 47, by omega, by omega, w16ProjectionD9Device71_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop128 : b ≤ 128
        · refine ⟨w16ProjectionD9Device74, 89, 48, 128, by omega, by omega, w16ProjectionD9Device74_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop377 : b ≤ 377
          · refine ⟨w16ProjectionD9Device77, 89, 129, 377, by omega, by omega, w16ProjectionD9Device77_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            refine ⟨w16ProjectionD9Device78, 89, 378, 485, by omega, by omega, w16ProjectionD9Device78_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
  ·
    by_cases hstop49 : b ≤ 49
    · refine ⟨w16ProjectionD9Device79, 89, 1, 49, by omega, by omega, w16ProjectionD9Device79_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop182 : b ≤ 182
      · refine ⟨w16ProjectionD9Device74, 89, 50, 182, by omega, by omega, w16ProjectionD9Device74_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨w16ProjectionD9Device77, 89, 183, 485, by omega, by omega, w16ProjectionD9Device77_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop104 : b ≤ 104
    · refine ⟨w16ProjectionD9Device80, 89, 1, 104, by omega, by omega, w16ProjectionD9Device80_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop389 : b ≤ 389
      · refine ⟨w16ProjectionD9Device76, 89, 105, 389, by omega, by omega, w16ProjectionD9Device76_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨w16ProjectionD9Device77, 89, 390, 485, by omega, by omega, w16ProjectionD9Device77_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel

theorem projected2601_9_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2750)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 485)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 36000000000000000 := by
  by_cases hcut37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh w16ProjectionD9Band1 hp ha hpos (by omega) (by omega) hs hz
  ·
    by_cases hcut60 : a ≤ 60
    · exact schedule_count hlo hhi hl hh w16ProjectionD9Band38 hp ha hpos (by omega) (by omega) hs hz
    ·
      by_cases hcut89 : a ≤ 89
      · exact schedule_count hlo hhi hl hh w16ProjectionD9Band61 hp ha hpos (by omega) (by omega) hs hz
      ·
        by_cases hcut140 : a ≤ 140
        · exact schedule_count hlo hhi hl hh w16ProjectionD9Band90 hp ha hpos (by omega) (by omega) hs hz
        ·
          by_cases hcut235 : a ≤ 235
          · exact schedule_count hlo hhi hl hh w16ProjectionD9Band141 hp ha hpos (by omega) (by omega) hs hz
          ·
            by_cases hcut355 : a ≤ 355
            · exact schedule_count hlo hhi hl hh w16ProjectionD9Band236 hp ha hpos (by omega) (by omega) hs hz
            ·
              exact schedule_count hlo hhi hl hh w16ProjectionD9Band356 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected2601_9_7045

end Koala7039.Projection
