import ProximityPrize.SubmissionBinaryLower.LargeGapScalar6410_Core
import ProximityPrize.SubmissionBinaryLower.LargeGapCover6410_Band1A
import ProximityPrize.SubmissionBinaryLower.LargeGapCover6410_Band1B
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410LargeGapScalar
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (cLiftZ G_val)
open B6410LargeGap
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem band1Lower_scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : wYZ 1 f.F ≤ 192)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5454042)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 14806)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1482028 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 200_000_000_000 := by
  by_cases w26 : f.WF≤5414905
  ·
    by_cases w12 : f.WF≤5349369
    ·
      by_cases w5 : f.WF≤5292025
      ·
        by_cases w2 : f.WF≤5267449
        ·
          by_cases w0 : f.WF≤5251065
          ·
            exact scalar_of_ticket band1LowerTicket0 _ _ band1LowerTicket0_q1 f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5251065; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w1 : f.WF≤5259257
            ·
              exact scalar_of_ticket band1LowerTicket1 _ _ band1LowerTicket1_q1 f lift seed (by change 5251066≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket2 _ _ band1LowerTicket2_q1 f lift seed (by change 5259258≤f.WF; omega) (by change f.WF≤5267449; omega) ncap S Az deg onF many agree forced gap
        ·
          by_cases w3 : f.WF≤5275641
          ·
            exact scalar_of_ticket band1LowerTicket3 _ _ band1LowerTicket3_q1 f lift seed (by change 5267450≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w4 : f.WF≤5283833
            ·
              exact scalar_of_ticket band1LowerTicket4 _ _ band1LowerTicket4_q1 f lift seed (by change 5275642≤f.WF; omega) (by change f.WF≤5283833; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket5 _ _ band1LowerTicket5_q1 f lift seed (by change 5283834≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S Az deg onF many agree forced gap
      ·
        by_cases w8 : f.WF≤5316601
        ·
          by_cases w6 : f.WF≤5300217
          ·
            exact scalar_of_ticket band1LowerTicket6 _ _ band1LowerTicket6_q1 f lift seed (by change 5292026≤f.WF; omega) (by change f.WF≤5300217; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w7 : f.WF≤5308409
            ·
              exact scalar_of_ticket band1LowerTicket7 _ _ band1LowerTicket7_q1 f lift seed (by change 5300218≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket8 _ _ band1LowerTicket8_q1 f lift seed (by change 5308410≤f.WF; omega) (by change f.WF≤5316601; omega) ncap S Az deg onF many agree forced gap
        ·
          by_cases w10 : f.WF≤5332985
          ·
            by_cases w9 : f.WF≤5324793
            ·
              exact scalar_of_ticket band1LowerTicket9 _ _ band1LowerTicket9_q1 f lift seed (by change 5316602≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket10 _ _ band1LowerTicket10_q1 f lift seed (by change 5324794≤f.WF; omega) (by change f.WF≤5332985; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w11 : f.WF≤5341177
            ·
              exact scalar_of_ticket band1LowerTicket11 _ _ band1LowerTicket11_q1 f lift seed (by change 5332986≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket12 _ _ band1LowerTicket12_q1 f lift seed (by change 5341178≤f.WF; omega) (by change f.WF≤5349369; omega) ncap S Az deg onF many agree forced gap
    ·
      by_cases w19 : f.WF≤5386233
      ·
        by_cases w15 : f.WF≤5369849
        ·
          by_cases w13 : f.WF≤5357561
          ·
            exact scalar_of_ticket band1LowerTicket13 _ _ band1LowerTicket13_q1 f lift seed (by change 5349370≤f.WF; omega) (by change f.WF≤5357561; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w14 : f.WF≤5365753
            ·
              exact scalar_of_ticket band1LowerTicket14 _ _ band1LowerTicket14_q1 f lift seed (by change 5357562≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket15 _ _ band1LowerTicket15_q1 f lift seed (by change 5365754≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S Az deg onF many agree forced gap
        ·
          by_cases w17 : f.WF≤5378041
          ·
            by_cases w16 : f.WF≤5373945
            ·
              exact scalar_of_ticket band1LowerTicket16 _ _ band1LowerTicket16_q1 f lift seed (by change 5369850≤f.WF; omega) (by change f.WF≤5373945; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket17 _ _ band1LowerTicket17_q1 f lift seed (by change 5373946≤f.WF; omega) (by change f.WF≤5378041; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w18 : f.WF≤5382137
            ·
              exact scalar_of_ticket band1LowerTicket18 _ _ band1LowerTicket18_q1 f lift seed (by change 5378042≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket19 _ _ band1LowerTicket19_q1 f lift seed (by change 5382138≤f.WF; omega) (by change f.WF≤5386233; omega) ncap S Az deg onF many agree forced gap
      ·
        by_cases w22 : f.WF≤5398521
        ·
          by_cases w20 : f.WF≤5390329
          ·
            exact scalar_of_ticket band1LowerTicket20 _ _ band1LowerTicket20_q1 f lift seed (by change 5386234≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w21 : f.WF≤5394425
            ·
              exact scalar_of_ticket band1LowerTicket21 _ _ band1LowerTicket21_q1 f lift seed (by change 5390330≤f.WF; omega) (by change f.WF≤5394425; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket22 _ _ band1LowerTicket22_q1 f lift seed (by change 5394426≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S Az deg onF many agree forced gap
        ·
          by_cases w24 : f.WF≤5406713
          ·
            by_cases w23 : f.WF≤5402617
            ·
              exact scalar_of_ticket band1LowerTicket23 _ _ band1LowerTicket23_q1 f lift seed (by change 5398522≤f.WF; omega) (by change f.WF≤5402617; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket24 _ _ band1LowerTicket24_q1 f lift seed (by change 5402618≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w25 : f.WF≤5410809
            ·
              exact scalar_of_ticket band1LowerTicket25 _ _ band1LowerTicket25_q1 f lift seed (by change 5406714≤f.WF; omega) (by change f.WF≤5410809; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket26 _ _ band1LowerTicket26_q1 f lift seed (by change 5410810≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S Az deg onF many agree forced gap
  ·
    by_cases w40 : f.WF≤5443577
    ·
      by_cases w33 : f.WF≤5431289
      ·
        by_cases w29 : f.WF≤5423097
        ·
          by_cases w27 : f.WF≤5419001
          ·
            exact scalar_of_ticket band1LowerTicket27 _ _ band1LowerTicket27_q1 f lift seed (by change 5414906≤f.WF; omega) (by change f.WF≤5419001; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w28 : f.WF≤5421049
            ·
              exact scalar_of_ticket band1LowerTicket28 _ _ band1LowerTicket28_q1 f lift seed (by change 5419002≤f.WF; omega) (by change f.WF≤5421049; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket29 _ _ band1LowerTicket29_q1 f lift seed (by change 5421050≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S Az deg onF many agree forced gap
        ·
          by_cases w31 : f.WF≤5427193
          ·
            by_cases w30 : f.WF≤5425145
            ·
              exact scalar_of_ticket band1LowerTicket30 _ _ band1LowerTicket30_q1 f lift seed (by change 5423098≤f.WF; omega) (by change f.WF≤5425145; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket31 _ _ band1LowerTicket31_q1 f lift seed (by change 5425146≤f.WF; omega) (by change f.WF≤5427193; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w32 : f.WF≤5429241
            ·
              exact scalar_of_ticket band1LowerTicket32 _ _ band1LowerTicket32_q1 f lift seed (by change 5427194≤f.WF; omega) (by change f.WF≤5429241; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket33 _ _ band1LowerTicket33_q1 f lift seed (by change 5429242≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S Az deg onF many agree forced gap
      ·
        by_cases w36 : f.WF≤5437433
        ·
          by_cases w34 : f.WF≤5433337
          ·
            exact scalar_of_ticket band1LowerTicket34 _ _ band1LowerTicket34_q1 f lift seed (by change 5431290≤f.WF; omega) (by change f.WF≤5433337; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w35 : f.WF≤5435385
            ·
              exact scalar_of_ticket band1LowerTicket35 _ _ band1LowerTicket35_q1 f lift seed (by change 5433338≤f.WF; omega) (by change f.WF≤5435385; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket36 _ _ band1LowerTicket36_q1 f lift seed (by change 5435386≤f.WF; omega) (by change f.WF≤5437433; omega) ncap S Az deg onF many agree forced gap
        ·
          by_cases w38 : f.WF≤5441529
          ·
            by_cases w37 : f.WF≤5439481
            ·
              exact scalar_of_ticket band1LowerTicket37 _ _ band1LowerTicket37_q1 f lift seed (by change 5437434≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket38 _ _ band1LowerTicket38_q1 f lift seed (by change 5439482≤f.WF; omega) (by change f.WF≤5441529; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w39 : f.WF≤5442553
            ·
              exact scalar_of_ticket band1LowerTicket39 _ _ band1LowerTicket39_q1 f lift seed (by change 5441530≤f.WF; omega) (by change f.WF≤5442553; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket40 _ _ band1LowerTicket40_q1 f lift seed (by change 5442554≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S Az deg onF many agree forced gap
    ·
      by_cases w47 : f.WF≤5450745
      ·
        by_cases w43 : f.WF≤5446649
        ·
          by_cases w41 : f.WF≤5444601
          ·
            exact scalar_of_ticket band1LowerTicket41 _ _ band1LowerTicket41_q1 f lift seed (by change 5443578≤f.WF; omega) (by change f.WF≤5444601; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w42 : f.WF≤5445625
            ·
              exact scalar_of_ticket band1LowerTicket42 _ _ band1LowerTicket42_q1 f lift seed (by change 5444602≤f.WF; omega) (by change f.WF≤5445625; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket43 _ _ band1LowerTicket43_q1 f lift seed (by change 5445626≤f.WF; omega) (by change f.WF≤5446649; omega) ncap S Az deg onF many agree forced gap
        ·
          by_cases w45 : f.WF≤5448697
          ·
            by_cases w44 : f.WF≤5447673
            ·
              exact scalar_of_ticket band1LowerTicket44 _ _ band1LowerTicket44_q1 f lift seed (by change 5446650≤f.WF; omega) (by change f.WF≤5447673; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket45 _ _ band1LowerTicket45_q1 f lift seed (by change 5447674≤f.WF; omega) (by change f.WF≤5448697; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w46 : f.WF≤5449721
            ·
              exact scalar_of_ticket band1LowerTicket46 _ _ band1LowerTicket46_q1 f lift seed (by change 5448698≤f.WF; omega) (by change f.WF≤5449721; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket47 _ _ band1LowerTicket47_q1 f lift seed (by change 5449722≤f.WF; omega) (by change f.WF≤5450745; omega) ncap S Az deg onF many agree forced gap
      ·
        by_cases w50 : f.WF≤5452281
        ·
          by_cases w48 : f.WF≤5451257
          ·
            exact scalar_of_ticket band1LowerTicket48 _ _ band1LowerTicket48_q1 f lift seed (by change 5450746≤f.WF; omega) (by change f.WF≤5451257; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w49 : f.WF≤5451769
            ·
              exact scalar_of_ticket band1LowerTicket49 _ _ band1LowerTicket49_q1 f lift seed (by change 5451258≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket50 _ _ band1LowerTicket50_q1 f lift seed (by change 5451770≤f.WF; omega) (by change f.WF≤5452281; omega) ncap S Az deg onF many agree forced gap
        ·
          by_cases w52 : f.WF≤5453305
          ·
            by_cases w51 : f.WF≤5452793
            ·
              exact scalar_of_ticket band1LowerTicket51 _ _ band1LowerTicket51_q1 f lift seed (by change 5452282≤f.WF; omega) (by change f.WF≤5452793; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket52 _ _ band1LowerTicket52_q1 f lift seed (by change 5452794≤f.WF; omega) (by change f.WF≤5453305; omega) ncap S Az deg onF many agree forced gap
          ·
            by_cases w53 : f.WF≤5453817
            ·
              exact scalar_of_ticket band1LowerTicket53 _ _ band1LowerTicket53_q1 f lift seed (by change 5453306≤f.WF; omega) (by change f.WF≤5453817; omega) ncap S Az deg onF many agree forced gap
            ·
              exact scalar_of_ticket band1LowerTicket54 _ _ band1LowerTicket54_q1 f lift seed (by change 5453818≤f.WF; omega) (by change f.WF≤5454042; omega) ncap S Az deg onF many agree forced gap

end ProximityPrize.SubmissionBinaryLower.B6410LargeGapScalar
