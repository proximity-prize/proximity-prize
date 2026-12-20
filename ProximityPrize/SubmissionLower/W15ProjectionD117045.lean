import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.W15ProjectionD11Rows7045PartBundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w15ProjectionD11Band1 : schedule 2341 2600 11 1 37 57200000000000000 ⟨5973355416854919,107220119416879305,11800000000000⟩ 0 1 w15ProjectionD11Device1 91 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w15ProjectionD11Device1_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w15ProjectionD11Device2, 91, 1, 1, by omega, by omega, w15ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop12 : b ≤ 12
      · refine ⟨w15ProjectionD11Device3, 89, 2, 12, by omega, by omega, w15ProjectionD11Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop18 : b ≤ 18
        · refine ⟨w15ProjectionD11Device4, 89, 13, 18, by omega, by omega, w15ProjectionD11Device4_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop28 : b ≤ 28
          · refine ⟨w15ProjectionD11Device5, 89, 19, 28, by omega, by omega, w15ProjectionD11Device5_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            refine ⟨w15ProjectionD11Device6, 89, 29, 37, by omega, by omega, w15ProjectionD11Device6_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
  ·
    by_cases hstop23 : b ≤ 23
    · refine ⟨w15ProjectionD11Device3, 90, 1, 23, by omega, by omega, w15ProjectionD11Device3_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w15ProjectionD11Device5, 89, 24, 37, by omega, by omega, w15ProjectionD11Device5_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w15ProjectionD11Device7, 89, 1, 37, by omega, by omega, w15ProjectionD11Device7_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel
  ·
    refine ⟨w15ProjectionD11Device8, 89, 1, 37, by omega, by omega, w15ProjectionD11Device8_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w15ProjectionD11Band38 : schedule 2341 2600 11 38 60 57200000000000000 ⟨5973355416854919,102535419993134832,532322158193835⟩ 0 1 w15ProjectionD11Device1 91 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w15ProjectionD11Device1_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w15ProjectionD11Device2, 91, 1, 1, by omega, by omega, w15ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop12 : b ≤ 12
      · refine ⟨w15ProjectionD11Device3, 89, 2, 12, by omega, by omega, w15ProjectionD11Device3_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop19 : b ≤ 19
        · refine ⟨w15ProjectionD11Device4, 89, 13, 19, by omega, by omega, w15ProjectionD11Device4_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop31 : b ≤ 31
          · refine ⟨w15ProjectionD11Device5, 89, 20, 31, by omega, by omega, w15ProjectionD11Device5_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop48 : b ≤ 48
            · refine ⟨w15ProjectionD11Device9, 89, 32, 48, by omega, by omega, w15ProjectionD11Device9_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              refine ⟨w15ProjectionD11Device10, 89, 49, 60, by omega, by omega, w15ProjectionD11Device10_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
  ·
    by_cases hstop24 : b ≤ 24
    · refine ⟨w15ProjectionD11Device11, 90, 1, 24, by omega, by omega, w15ProjectionD11Device11_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w15ProjectionD11Device5, 89, 25, 60, by omega, by omega, w15ProjectionD11Device5_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w15ProjectionD11Device12, 89, 1, 60, by omega, by omega, w15ProjectionD11Device12_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel
  ·
    refine ⟨w15ProjectionD11Device8, 89, 1, 60, by omega, by omega, w15ProjectionD11Device8_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w15ProjectionD11Band61 : schedule 2341 2600 11 61 89 57200000000000000 ⟨6578652225577653,93392630257255992,456967367348481⟩ 0 1 w15ProjectionD11Device1 91 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w15ProjectionD11Device1_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w15ProjectionD11Device2, 91, 1, 1, by omega, by omega, w15ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop10 : b ≤ 10
      · refine ⟨w15ProjectionD11Device11, 90, 2, 10, by omega, by omega, w15ProjectionD11Device11_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop27 : b ≤ 27
        · refine ⟨w15ProjectionD11Device13, 89, 11, 27, by omega, by omega, w15ProjectionD11Device13_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop65 : b ≤ 65
          · refine ⟨w15ProjectionD11Device14, 89, 28, 65, by omega, by omega, w15ProjectionD11Device14_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            refine ⟨w15ProjectionD11Device15, 89, 66, 89, by omega, by omega, w15ProjectionD11Device15_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
  ·
    by_cases hstop31 : b ≤ 31
    · refine ⟨w15ProjectionD11Device16, 89, 1, 31, by omega, by omega, w15ProjectionD11Device16_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w15ProjectionD11Device14, 89, 32, 89, by omega, by omega, w15ProjectionD11Device14_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w15ProjectionD11Device17, 89, 1, 89, by omega, by omega, w15ProjectionD11Device17_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel
  ·
    refine ⟨w15ProjectionD11Device18, 89, 1, 89, by omega, by omega, w15ProjectionD11Device18_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w15ProjectionD11Band90 : schedule 2341 2600 11 90 140 57200000000000000 ⟨5003104908797754,95921516273508780,466099105630243⟩ 0 1 w15ProjectionD11Device19 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w15ProjectionD11Device19_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w15ProjectionD11Device2, 91, 1, 1, by omega, by omega, w15ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop10 : b ≤ 10
      · refine ⟨w15ProjectionD11Device20, 90, 2, 10, by omega, by omega, w15ProjectionD11Device20_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop30 : b ≤ 30
        · refine ⟨w15ProjectionD11Device21, 89, 11, 30, by omega, by omega, w15ProjectionD11Device21_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop75 : b ≤ 75
          · refine ⟨w15ProjectionD11Device22, 89, 31, 75, by omega, by omega, w15ProjectionD11Device22_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            refine ⟨w15ProjectionD11Device23, 89, 76, 140, by omega, by omega, w15ProjectionD11Device23_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
  ·
    by_cases hstop53 : b ≤ 53
    · refine ⟨w15ProjectionD11Device24, 89, 1, 53, by omega, by omega, w15ProjectionD11Device24_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w15ProjectionD11Device22, 89, 54, 140, by omega, by omega, w15ProjectionD11Device22_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w15ProjectionD11Device25, 89, 1, 140, by omega, by omega, w15ProjectionD11Device25_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel
  ·
    refine ⟨w15ProjectionD11Device26, 89, 1, 140, by omega, by omega, w15ProjectionD11Device26_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w15ProjectionD11Band141 : schedule 2341 2600 11 141 235 57200000000000000 ⟨5003104908797754,76773457107252794,639193539701914⟩ 0 1 w15ProjectionD11Device27 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w15ProjectionD11Device27_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w15ProjectionD11Device2, 91, 1, 1, by omega, by omega, w15ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop7 : b ≤ 7
      · refine ⟨w15ProjectionD11Device20, 90, 2, 7, by omega, by omega, w15ProjectionD11Device20_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop25 : b ≤ 25
        · refine ⟨w15ProjectionD11Device28, 89, 8, 25, by omega, by omega, w15ProjectionD11Device28_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop81 : b ≤ 81
          · refine ⟨w15ProjectionD11Device29, 89, 26, 81, by omega, by omega, w15ProjectionD11Device29_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            refine ⟨w15ProjectionD11Device30, 89, 82, 235, by omega, by omega, w15ProjectionD11Device30_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
  ·
    by_cases hstop57 : b ≤ 57
    · refine ⟨w15ProjectionD11Device31, 89, 1, 57, by omega, by omega, w15ProjectionD11Device31_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w15ProjectionD11Device32, 89, 58, 235, by omega, by omega, w15ProjectionD11Device32_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop162 : b ≤ 162
    · refine ⟨w15ProjectionD11Device33, 89, 1, 162, by omega, by omega, w15ProjectionD11Device33_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w15ProjectionD11Device32, 89, 163, 235, by omega, by omega, w15ProjectionD11Device32_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    refine ⟨w15ProjectionD11Device34, 89, 1, 235, by omega, by omega, w15ProjectionD11Device34_ok, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]
    decide +kernel

private theorem w15ProjectionD11Band236 : schedule 2341 2600 11 236 355 57200000000000000 ⟨4779719608460692,57444138982792814,574028008450076⟩ 0 1 w15ProjectionD11Device35 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w15ProjectionD11Device35_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w15ProjectionD11Device2, 91, 1, 1, by omega, by omega, w15ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop4 : b ≤ 4
      · refine ⟨w15ProjectionD11Device2, 91, 2, 4, by omega, by omega, w15ProjectionD11Device2_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop7 : b ≤ 7
        · refine ⟨w15ProjectionD11Device36, 90, 5, 7, by omega, by omega, w15ProjectionD11Device36_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop22 : b ≤ 22
          · refine ⟨w15ProjectionD11Device37, 89, 8, 22, by omega, by omega, w15ProjectionD11Device37_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop66 : b ≤ 66
            · refine ⟨w15ProjectionD11Device38, 89, 23, 66, by omega, by omega, w15ProjectionD11Device38_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop161 : b ≤ 161
              · refine ⟨w15ProjectionD11Device39, 89, 67, 161, by omega, by omega, w15ProjectionD11Device39_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                refine ⟨w15ProjectionD11Device40, 89, 162, 355, by omega, by omega, w15ProjectionD11Device40_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
  ·
    by_cases hstop50 : b ≤ 50
    · refine ⟨w15ProjectionD11Device41, 89, 1, 50, by omega, by omega, w15ProjectionD11Device41_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop210 : b ≤ 210
      · refine ⟨w15ProjectionD11Device42, 89, 51, 210, by omega, by omega, w15ProjectionD11Device42_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨w15ProjectionD11Device40, 89, 211, 355, by omega, by omega, w15ProjectionD11Device40_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop144 : b ≤ 144
    · refine ⟨w15ProjectionD11Device43, 89, 1, 144, by omega, by omega, w15ProjectionD11Device43_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w15ProjectionD11Device39, 89, 145, 355, by omega, by omega, w15ProjectionD11Device39_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop241 : b ≤ 241
    · refine ⟨w15ProjectionD11Device44, 89, 1, 241, by omega, by omega, w15ProjectionD11Device44_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w15ProjectionD11Device39, 89, 242, 355, by omega, by omega, w15ProjectionD11Device39_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel

private theorem w15ProjectionD11Band356 : schedule 2341 2600 11 356 490 57200000000000000 ⟨4687801923682602,47684652741896033,571146830688465⟩ 0 1 w15ProjectionD11Device45 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, w15ProjectionD11Device45_ok,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hrmax b hb hbmax
  interval_cases r
  ·
    by_cases hstop1 : b ≤ 1
    · refine ⟨w15ProjectionD11Device2, 91, 1, 1, by omega, by omega, w15ProjectionD11Device2_ok, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]
      decide +kernel
    ·
      by_cases hstop3 : b ≤ 3
      · refine ⟨w15ProjectionD11Device2, 91, 2, 3, by omega, by omega, w15ProjectionD11Device2_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        by_cases hstop4 : b ≤ 4
        · refine ⟨w15ProjectionD11Device46, 91, 4, 4, by omega, by omega, w15ProjectionD11Device46_ok, by decide +kernel, ?_⟩
          rw [if_neg (by omega)]
          decide +kernel
        ·
          by_cases hstop5 : b ≤ 5
          · refine ⟨w15ProjectionD11Device36, 90, 5, 5, by omega, by omega, w15ProjectionD11Device36_ok, by decide +kernel, ?_⟩
            rw [if_neg (by omega)]
            decide +kernel
          ·
            by_cases hstop15 : b ≤ 15
            · refine ⟨w15ProjectionD11Device47, 89, 6, 15, by omega, by omega, w15ProjectionD11Device47_ok, by decide +kernel, ?_⟩
              rw [if_neg (by omega)]
              decide +kernel
            ·
              by_cases hstop48 : b ≤ 48
              · refine ⟨w15ProjectionD11Device48, 89, 16, 48, by omega, by omega, w15ProjectionD11Device48_ok, by decide +kernel, ?_⟩
                rw [if_neg (by omega)]
                decide +kernel
              ·
                by_cases hstop132 : b ≤ 132
                · refine ⟨w15ProjectionD11Device49, 89, 49, 132, by omega, by omega, w15ProjectionD11Device49_ok, by decide +kernel, ?_⟩
                  rw [if_neg (by omega)]
                  decide +kernel
                ·
                  by_cases hstop360 : b ≤ 360
                  · refine ⟨w15ProjectionD11Device50, 89, 133, 360, by omega, by omega, w15ProjectionD11Device50_ok, by decide +kernel, ?_⟩
                    rw [if_neg (by omega)]
                    decide +kernel
                  ·
                    refine ⟨w15ProjectionD11Device51, 89, 361, 490, by omega, by omega, w15ProjectionD11Device51_ok, by decide +kernel, ?_⟩
                    rw [if_neg (by omega)]
                    decide +kernel
  ·
    by_cases hstop45 : b ≤ 45
    · refine ⟨w15ProjectionD11Device52, 89, 1, 45, by omega, by omega, w15ProjectionD11Device52_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      by_cases hstop222 : b ≤ 222
      · refine ⟨w15ProjectionD11Device53, 89, 46, 222, by omega, by omega, w15ProjectionD11Device53_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
      ·
        refine ⟨w15ProjectionD11Device50, 89, 223, 490, by omega, by omega, w15ProjectionD11Device50_ok, by decide +kernel, ?_⟩
        rw [if_neg (by omega)]
        decide +kernel
  ·
    by_cases hstop124 : b ≤ 124
    · refine ⟨w15ProjectionD11Device54, 89, 1, 124, by omega, by omega, w15ProjectionD11Device54_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w15ProjectionD11Device55, 89, 125, 490, by omega, by omega, w15ProjectionD11Device55_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
  ·
    by_cases hstop230 : b ≤ 230
    · refine ⟨w15ProjectionD11Device56, 89, 1, 230, by omega, by omega, w15ProjectionD11Device56_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel
    ·
      refine ⟨w15ProjectionD11Device50, 89, 231, 490, by omega, by omega, w15ProjectionD11Device50_ok, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]
      decide +kernel

theorem projected2341_11_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2341 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2600)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 57200000000000000 := by
  by_cases hcut37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh w15ProjectionD11Band1 hp ha hpos (by omega) (by omega) hs hz
  ·
    by_cases hcut60 : a ≤ 60
    · exact schedule_count hlo hhi hl hh w15ProjectionD11Band38 hp ha hpos (by omega) (by omega) hs hz
    ·
      by_cases hcut89 : a ≤ 89
      · exact schedule_count hlo hhi hl hh w15ProjectionD11Band61 hp ha hpos (by omega) (by omega) hs hz
      ·
        by_cases hcut140 : a ≤ 140
        · exact schedule_count hlo hhi hl hh w15ProjectionD11Band90 hp ha hpos (by omega) (by omega) hs hz
        ·
          by_cases hcut235 : a ≤ 235
          · exact schedule_count hlo hhi hl hh w15ProjectionD11Band141 hp ha hpos (by omega) (by omega) hs hz
          ·
            by_cases hcut355 : a ≤ 355
            · exact schedule_count hlo hhi hl hh w15ProjectionD11Band236 hp ha hpos (by omega) (by omega) hs hz
            ·
              exact schedule_count hlo hhi hl hh w15ProjectionD11Band356 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected2341_11_7045

end Koala7039.Projection
