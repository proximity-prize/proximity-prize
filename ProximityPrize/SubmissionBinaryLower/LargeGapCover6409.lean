import ProximityPrize.SubmissionBinaryLower.LargeGapCover6409_Band2
import ProximityPrize.SubmissionBinaryLower.LargeGapCover6409_Band1A
import ProximityPrize.SubmissionBinaryLower.LargeGapCover6409_Band1B
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6409LargeGap
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (BadOn6407)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem band1Lower_labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F≤192)
    (low : 5242874≤f.WF) (high : f.WF≤5480441)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤12258)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1482188≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤199999000000000000*q := by
  by_cases w39 : f.WF≤5453817
  ·
    by_cases w19 : f.WF≤5394425
    ·
      by_cases w9 : f.WF≤5324793
      ·
        by_cases w4 : f.WF≤5283833
        ·
          by_cases w2 : f.WF≤5267449
          ·
            by_cases w1 : f.WF≤5259257
            ·
              by_cases w0 : f.WF≤5251065
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket0 _ _ _ band1LowerTicket0_q1 f seed
                    (by change 5242874≤f.WF; omega) (by change f.WF≤5251065; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket0 _ _ _ band1LowerTicket0_q2 f seed
                    (by change 5242874≤f.WF; omega) (by change f.WF≤5251065; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket1 _ _ _ band1LowerTicket1_q1 f seed
                    (by change 5251066≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket1 _ _ _ band1LowerTicket1_q2 f seed
                    (by change 5251066≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket2 _ _ _ band1LowerTicket2_q1 f seed
                  (by change 5259258≤f.WF; omega) (by change f.WF≤5267449; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket2 _ _ _ band1LowerTicket2_q2 f seed
                  (by change 5259258≤f.WF; omega) (by change f.WF≤5267449; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w3 : f.WF≤5275641
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket3 _ _ _ band1LowerTicket3_q1 f seed
                  (by change 5267450≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket3 _ _ _ band1LowerTicket3_q2 f seed
                  (by change 5267450≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket4 _ _ _ band1LowerTicket4_q1 f seed
                  (by change 5275642≤f.WF; omega) (by change f.WF≤5283833; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket4 _ _ _ band1LowerTicket4_q2 f seed
                  (by change 5275642≤f.WF; omega) (by change f.WF≤5283833; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w7 : f.WF≤5308409
          ·
            by_cases w6 : f.WF≤5300217
            ·
              by_cases w5 : f.WF≤5292025
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket5 _ _ _ band1LowerTicket5_q1 f seed
                    (by change 5283834≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket5 _ _ _ band1LowerTicket5_q2 f seed
                    (by change 5283834≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket6 _ _ _ band1LowerTicket6_q1 f seed
                    (by change 5292026≤f.WF; omega) (by change f.WF≤5300217; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket6 _ _ _ band1LowerTicket6_q2 f seed
                    (by change 5292026≤f.WF; omega) (by change f.WF≤5300217; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket7 _ _ _ band1LowerTicket7_q1 f seed
                  (by change 5300218≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket7 _ _ _ band1LowerTicket7_q2 f seed
                  (by change 5300218≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w8 : f.WF≤5316601
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket8 _ _ _ band1LowerTicket8_q1 f seed
                  (by change 5308410≤f.WF; omega) (by change f.WF≤5316601; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket8 _ _ _ band1LowerTicket8_q2 f seed
                  (by change 5308410≤f.WF; omega) (by change f.WF≤5316601; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket9 _ _ _ band1LowerTicket9_q1 f seed
                  (by change 5316602≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket9 _ _ _ band1LowerTicket9_q2 f seed
                  (by change 5316602≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases w14 : f.WF≤5365753
        ·
          by_cases w12 : f.WF≤5349369
          ·
            by_cases w11 : f.WF≤5341177
            ·
              by_cases w10 : f.WF≤5332985
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket10 _ _ _ band1LowerTicket10_q1 f seed
                    (by change 5324794≤f.WF; omega) (by change f.WF≤5332985; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket10 _ _ _ band1LowerTicket10_q2 f seed
                    (by change 5324794≤f.WF; omega) (by change f.WF≤5332985; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket11 _ _ _ band1LowerTicket11_q1 f seed
                    (by change 5332986≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket11 _ _ _ band1LowerTicket11_q2 f seed
                    (by change 5332986≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket12 _ _ _ band1LowerTicket12_q1 f seed
                  (by change 5341178≤f.WF; omega) (by change f.WF≤5349369; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket12 _ _ _ band1LowerTicket12_q2 f seed
                  (by change 5341178≤f.WF; omega) (by change f.WF≤5349369; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w13 : f.WF≤5357561
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket13 _ _ _ band1LowerTicket13_q1 f seed
                  (by change 5349370≤f.WF; omega) (by change f.WF≤5357561; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket13 _ _ _ band1LowerTicket13_q2 f seed
                  (by change 5349370≤f.WF; omega) (by change f.WF≤5357561; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket14 _ _ _ band1LowerTicket14_q1 f seed
                  (by change 5357562≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket14 _ _ _ band1LowerTicket14_q2 f seed
                  (by change 5357562≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w17 : f.WF≤5386233
          ·
            by_cases w16 : f.WF≤5382137
            ·
              by_cases w15 : f.WF≤5373945
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket15 _ _ _ band1LowerTicket15_q1 f seed
                    (by change 5365754≤f.WF; omega) (by change f.WF≤5373945; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket15 _ _ _ band1LowerTicket15_q2 f seed
                    (by change 5365754≤f.WF; omega) (by change f.WF≤5373945; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket16 _ _ _ band1LowerTicket16_q1 f seed
                    (by change 5373946≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket16 _ _ _ band1LowerTicket16_q2 f seed
                    (by change 5373946≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket17 _ _ _ band1LowerTicket17_q1 f seed
                  (by change 5382138≤f.WF; omega) (by change f.WF≤5386233; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket17 _ _ _ band1LowerTicket17_q2 f seed
                  (by change 5382138≤f.WF; omega) (by change f.WF≤5386233; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w18 : f.WF≤5390329
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket18 _ _ _ band1LowerTicket18_q1 f seed
                  (by change 5386234≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket18 _ _ _ band1LowerTicket18_q2 f seed
                  (by change 5386234≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket19 _ _ _ band1LowerTicket19_q1 f seed
                  (by change 5390330≤f.WF; omega) (by change f.WF≤5394425; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket19 _ _ _ band1LowerTicket19_q2 f seed
                  (by change 5390330≤f.WF; omega) (by change f.WF≤5394425; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases w29 : f.WF≤5433337
      ·
        by_cases w24 : f.WF≤5414905
        ·
          by_cases w22 : f.WF≤5406713
          ·
            by_cases w21 : f.WF≤5402617
            ·
              by_cases w20 : f.WF≤5398521
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket20 _ _ _ band1LowerTicket20_q1 f seed
                    (by change 5394426≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket20 _ _ _ band1LowerTicket20_q2 f seed
                    (by change 5394426≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket21 _ _ _ band1LowerTicket21_q1 f seed
                    (by change 5398522≤f.WF; omega) (by change f.WF≤5402617; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket21 _ _ _ band1LowerTicket21_q2 f seed
                    (by change 5398522≤f.WF; omega) (by change f.WF≤5402617; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket22 _ _ _ band1LowerTicket22_q1 f seed
                  (by change 5402618≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket22 _ _ _ band1LowerTicket22_q2 f seed
                  (by change 5402618≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w23 : f.WF≤5410809
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket23 _ _ _ band1LowerTicket23_q1 f seed
                  (by change 5406714≤f.WF; omega) (by change f.WF≤5410809; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket23 _ _ _ band1LowerTicket23_q2 f seed
                  (by change 5406714≤f.WF; omega) (by change f.WF≤5410809; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket24 _ _ _ band1LowerTicket24_q1 f seed
                  (by change 5410810≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket24 _ _ _ band1LowerTicket24_q2 f seed
                  (by change 5410810≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w27 : f.WF≤5427193
          ·
            by_cases w26 : f.WF≤5423097
            ·
              by_cases w25 : f.WF≤5419001
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket25 _ _ _ band1LowerTicket25_q1 f seed
                    (by change 5414906≤f.WF; omega) (by change f.WF≤5419001; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket25 _ _ _ band1LowerTicket25_q2 f seed
                    (by change 5414906≤f.WF; omega) (by change f.WF≤5419001; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket26 _ _ _ band1LowerTicket26_q1 f seed
                    (by change 5419002≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket26 _ _ _ band1LowerTicket26_q2 f seed
                    (by change 5419002≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket27 _ _ _ band1LowerTicket27_q1 f seed
                  (by change 5423098≤f.WF; omega) (by change f.WF≤5427193; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket27 _ _ _ band1LowerTicket27_q2 f seed
                  (by change 5423098≤f.WF; omega) (by change f.WF≤5427193; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w28 : f.WF≤5431289
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket28 _ _ _ band1LowerTicket28_q1 f seed
                  (by change 5427194≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket28 _ _ _ band1LowerTicket28_q2 f seed
                  (by change 5427194≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket29 _ _ _ band1LowerTicket29_q1 f seed
                  (by change 5431290≤f.WF; omega) (by change f.WF≤5433337; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket29 _ _ _ band1LowerTicket29_q2 f seed
                  (by change 5431290≤f.WF; omega) (by change f.WF≤5433337; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases w34 : f.WF≤5443577
        ·
          by_cases w32 : f.WF≤5439481
          ·
            by_cases w31 : f.WF≤5437433
            ·
              by_cases w30 : f.WF≤5435385
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket30 _ _ _ band1LowerTicket30_q1 f seed
                    (by change 5433338≤f.WF; omega) (by change f.WF≤5435385; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket30 _ _ _ band1LowerTicket30_q2 f seed
                    (by change 5433338≤f.WF; omega) (by change f.WF≤5435385; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket31 _ _ _ band1LowerTicket31_q1 f seed
                    (by change 5435386≤f.WF; omega) (by change f.WF≤5437433; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket31 _ _ _ band1LowerTicket31_q2 f seed
                    (by change 5435386≤f.WF; omega) (by change f.WF≤5437433; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket32 _ _ _ band1LowerTicket32_q1 f seed
                  (by change 5437434≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket32 _ _ _ band1LowerTicket32_q2 f seed
                  (by change 5437434≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w33 : f.WF≤5441529
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket33 _ _ _ band1LowerTicket33_q1 f seed
                  (by change 5439482≤f.WF; omega) (by change f.WF≤5441529; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket33 _ _ _ band1LowerTicket33_q2 f seed
                  (by change 5439482≤f.WF; omega) (by change f.WF≤5441529; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket34 _ _ _ band1LowerTicket34_q1 f seed
                  (by change 5441530≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket34 _ _ _ band1LowerTicket34_q2 f seed
                  (by change 5441530≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w37 : f.WF≤5449721
          ·
            by_cases w36 : f.WF≤5447673
            ·
              by_cases w35 : f.WF≤5445625
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket35 _ _ _ band1LowerTicket35_q1 f seed
                    (by change 5443578≤f.WF; omega) (by change f.WF≤5445625; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket35 _ _ _ band1LowerTicket35_q2 f seed
                    (by change 5443578≤f.WF; omega) (by change f.WF≤5445625; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket36 _ _ _ band1LowerTicket36_q1 f seed
                    (by change 5445626≤f.WF; omega) (by change f.WF≤5447673; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket36 _ _ _ band1LowerTicket36_q2 f seed
                    (by change 5445626≤f.WF; omega) (by change f.WF≤5447673; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket37 _ _ _ band1LowerTicket37_q1 f seed
                  (by change 5447674≤f.WF; omega) (by change f.WF≤5449721; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket37 _ _ _ band1LowerTicket37_q2 f seed
                  (by change 5447674≤f.WF; omega) (by change f.WF≤5449721; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w38 : f.WF≤5451769
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket38 _ _ _ band1LowerTicket38_q1 f seed
                  (by change 5449722≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket38 _ _ _ band1LowerTicket38_q2 f seed
                  (by change 5449722≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket39 _ _ _ band1LowerTicket39_q1 f seed
                  (by change 5451770≤f.WF; omega) (by change f.WF≤5453817; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket39 _ _ _ band1LowerTicket39_q2 f seed
                  (by change 5451770≤f.WF; omega) (by change f.WF≤5453817; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases w59 : f.WF≤5473785
    ·
      by_cases w49 : f.WF≤5466105
      ·
        by_cases w44 : f.WF≤5460985
        ·
          by_cases w42 : f.WF≤5458937
          ·
            by_cases w41 : f.WF≤5457913
            ·
              by_cases w40 : f.WF≤5455865
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket40 _ _ _ band1LowerTicket40_q1 f seed
                    (by change 5453818≤f.WF; omega) (by change f.WF≤5455865; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket40 _ _ _ band1LowerTicket40_q2 f seed
                    (by change 5453818≤f.WF; omega) (by change f.WF≤5455865; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket41 _ _ _ band1LowerTicket41_q1 f seed
                    (by change 5455866≤f.WF; omega) (by change f.WF≤5457913; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket41 _ _ _ band1LowerTicket41_q2 f seed
                    (by change 5455866≤f.WF; omega) (by change f.WF≤5457913; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket42 _ _ _ band1LowerTicket42_q1 f seed
                  (by change 5457914≤f.WF; omega) (by change f.WF≤5458937; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket42 _ _ _ band1LowerTicket42_q2 f seed
                  (by change 5457914≤f.WF; omega) (by change f.WF≤5458937; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w43 : f.WF≤5459961
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket43 _ _ _ band1LowerTicket43_q1 f seed
                  (by change 5458938≤f.WF; omega) (by change f.WF≤5459961; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket43 _ _ _ band1LowerTicket43_q2 f seed
                  (by change 5458938≤f.WF; omega) (by change f.WF≤5459961; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket44 _ _ _ band1LowerTicket44_q1 f seed
                  (by change 5459962≤f.WF; omega) (by change f.WF≤5460985; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket44 _ _ _ band1LowerTicket44_q2 f seed
                  (by change 5459962≤f.WF; omega) (by change f.WF≤5460985; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w47 : f.WF≤5464057
          ·
            by_cases w46 : f.WF≤5463033
            ·
              by_cases w45 : f.WF≤5462009
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket45 _ _ _ band1LowerTicket45_q1 f seed
                    (by change 5460986≤f.WF; omega) (by change f.WF≤5462009; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket45 _ _ _ band1LowerTicket45_q2 f seed
                    (by change 5460986≤f.WF; omega) (by change f.WF≤5462009; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket46 _ _ _ band1LowerTicket46_q1 f seed
                    (by change 5462010≤f.WF; omega) (by change f.WF≤5463033; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket46 _ _ _ band1LowerTicket46_q2 f seed
                    (by change 5462010≤f.WF; omega) (by change f.WF≤5463033; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket47 _ _ _ band1LowerTicket47_q1 f seed
                  (by change 5463034≤f.WF; omega) (by change f.WF≤5464057; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket47 _ _ _ band1LowerTicket47_q2 f seed
                  (by change 5463034≤f.WF; omega) (by change f.WF≤5464057; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w48 : f.WF≤5465081
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket48 _ _ _ band1LowerTicket48_q1 f seed
                  (by change 5464058≤f.WF; omega) (by change f.WF≤5465081; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket48 _ _ _ band1LowerTicket48_q2 f seed
                  (by change 5464058≤f.WF; omega) (by change f.WF≤5465081; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket49 _ _ _ band1LowerTicket49_q1 f seed
                  (by change 5465082≤f.WF; omega) (by change f.WF≤5466105; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket49 _ _ _ band1LowerTicket49_q2 f seed
                  (by change 5465082≤f.WF; omega) (by change f.WF≤5466105; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases w54 : f.WF≤5471225
        ·
          by_cases w52 : f.WF≤5469177
          ·
            by_cases w51 : f.WF≤5468153
            ·
              by_cases w50 : f.WF≤5467129
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket50 _ _ _ band1LowerTicket50_q1 f seed
                    (by change 5466106≤f.WF; omega) (by change f.WF≤5467129; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket50 _ _ _ band1LowerTicket50_q2 f seed
                    (by change 5466106≤f.WF; omega) (by change f.WF≤5467129; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket51 _ _ _ band1LowerTicket51_q1 f seed
                    (by change 5467130≤f.WF; omega) (by change f.WF≤5468153; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket51 _ _ _ band1LowerTicket51_q2 f seed
                    (by change 5467130≤f.WF; omega) (by change f.WF≤5468153; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket52 _ _ _ band1LowerTicket52_q1 f seed
                  (by change 5468154≤f.WF; omega) (by change f.WF≤5469177; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket52 _ _ _ band1LowerTicket52_q2 f seed
                  (by change 5468154≤f.WF; omega) (by change f.WF≤5469177; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w53 : f.WF≤5470201
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket53 _ _ _ band1LowerTicket53_q1 f seed
                  (by change 5469178≤f.WF; omega) (by change f.WF≤5470201; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket53 _ _ _ band1LowerTicket53_q2 f seed
                  (by change 5469178≤f.WF; omega) (by change f.WF≤5470201; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket54 _ _ _ band1LowerTicket54_q1 f seed
                  (by change 5470202≤f.WF; omega) (by change f.WF≤5471225; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket54 _ _ _ band1LowerTicket54_q2 f seed
                  (by change 5470202≤f.WF; omega) (by change f.WF≤5471225; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w57 : f.WF≤5472761
          ·
            by_cases w56 : f.WF≤5472249
            ·
              by_cases w55 : f.WF≤5471737
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket55 _ _ _ band1LowerTicket55_q1 f seed
                    (by change 5471226≤f.WF; omega) (by change f.WF≤5471737; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket55 _ _ _ band1LowerTicket55_q2 f seed
                    (by change 5471226≤f.WF; omega) (by change f.WF≤5471737; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket56 _ _ _ band1LowerTicket56_q1 f seed
                    (by change 5471738≤f.WF; omega) (by change f.WF≤5472249; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket56 _ _ _ band1LowerTicket56_q2 f seed
                    (by change 5471738≤f.WF; omega) (by change f.WF≤5472249; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket57 _ _ _ band1LowerTicket57_q1 f seed
                  (by change 5472250≤f.WF; omega) (by change f.WF≤5472761; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket57 _ _ _ band1LowerTicket57_q2 f seed
                  (by change 5472250≤f.WF; omega) (by change f.WF≤5472761; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w58 : f.WF≤5473273
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket58 _ _ _ band1LowerTicket58_q1 f seed
                  (by change 5472762≤f.WF; omega) (by change f.WF≤5473273; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket58 _ _ _ band1LowerTicket58_q2 f seed
                  (by change 5472762≤f.WF; omega) (by change f.WF≤5473273; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket59 _ _ _ band1LowerTicket59_q1 f seed
                  (by change 5473274≤f.WF; omega) (by change f.WF≤5473785; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket59 _ _ _ band1LowerTicket59_q2 f seed
                  (by change 5473274≤f.WF; omega) (by change f.WF≤5473785; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases w69 : f.WF≤5477881
      ·
        by_cases w64 : f.WF≤5476345
        ·
          by_cases w62 : f.WF≤5475321
          ·
            by_cases w61 : f.WF≤5474809
            ·
              by_cases w60 : f.WF≤5474297
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket60 _ _ _ band1LowerTicket60_q1 f seed
                    (by change 5473786≤f.WF; omega) (by change f.WF≤5474297; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket60 _ _ _ band1LowerTicket60_q2 f seed
                    (by change 5473786≤f.WF; omega) (by change f.WF≤5474297; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket61 _ _ _ band1LowerTicket61_q1 f seed
                    (by change 5474298≤f.WF; omega) (by change f.WF≤5474809; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket61 _ _ _ band1LowerTicket61_q2 f seed
                    (by change 5474298≤f.WF; omega) (by change f.WF≤5474809; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket62 _ _ _ band1LowerTicket62_q1 f seed
                  (by change 5474810≤f.WF; omega) (by change f.WF≤5475321; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket62 _ _ _ band1LowerTicket62_q2 f seed
                  (by change 5474810≤f.WF; omega) (by change f.WF≤5475321; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w63 : f.WF≤5475833
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket63 _ _ _ band1LowerTicket63_q1 f seed
                  (by change 5475322≤f.WF; omega) (by change f.WF≤5475833; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket63 _ _ _ band1LowerTicket63_q2 f seed
                  (by change 5475322≤f.WF; omega) (by change f.WF≤5475833; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket64 _ _ _ band1LowerTicket64_q1 f seed
                  (by change 5475834≤f.WF; omega) (by change f.WF≤5476345; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket64 _ _ _ band1LowerTicket64_q2 f seed
                  (by change 5475834≤f.WF; omega) (by change f.WF≤5476345; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w67 : f.WF≤5477369
          ·
            by_cases w66 : f.WF≤5477113
            ·
              by_cases w65 : f.WF≤5476857
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket65 _ _ _ band1LowerTicket65_q1 f seed
                    (by change 5476346≤f.WF; omega) (by change f.WF≤5476857; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket65 _ _ _ band1LowerTicket65_q2 f seed
                    (by change 5476346≤f.WF; omega) (by change f.WF≤5476857; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket66 _ _ _ band1LowerTicket66_q1 f seed
                    (by change 5476858≤f.WF; omega) (by change f.WF≤5477113; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket66 _ _ _ band1LowerTicket66_q2 f seed
                    (by change 5476858≤f.WF; omega) (by change f.WF≤5477113; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket67 _ _ _ band1LowerTicket67_q1 f seed
                  (by change 5477114≤f.WF; omega) (by change f.WF≤5477369; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket67 _ _ _ band1LowerTicket67_q2 f seed
                  (by change 5477114≤f.WF; omega) (by change f.WF≤5477369; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w68 : f.WF≤5477625
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket68 _ _ _ band1LowerTicket68_q1 f seed
                  (by change 5477370≤f.WF; omega) (by change f.WF≤5477625; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket68 _ _ _ band1LowerTicket68_q2 f seed
                  (by change 5477370≤f.WF; omega) (by change f.WF≤5477625; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket69 _ _ _ band1LowerTicket69_q1 f seed
                  (by change 5477626≤f.WF; omega) (by change f.WF≤5477881; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket69 _ _ _ band1LowerTicket69_q2 f seed
                  (by change 5477626≤f.WF; omega) (by change f.WF≤5477881; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases w74 : f.WF≤5479161
        ·
          by_cases w72 : f.WF≤5478649
          ·
            by_cases w71 : f.WF≤5478393
            ·
              by_cases w70 : f.WF≤5478137
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket70 _ _ _ band1LowerTicket70_q1 f seed
                    (by change 5477882≤f.WF; omega) (by change f.WF≤5478137; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket70 _ _ _ band1LowerTicket70_q2 f seed
                    (by change 5477882≤f.WF; omega) (by change f.WF≤5478137; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket71 _ _ _ band1LowerTicket71_q1 f seed
                    (by change 5478138≤f.WF; omega) (by change f.WF≤5478393; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket71 _ _ _ band1LowerTicket71_q2 f seed
                    (by change 5478138≤f.WF; omega) (by change f.WF≤5478393; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket72 _ _ _ band1LowerTicket72_q1 f seed
                  (by change 5478394≤f.WF; omega) (by change f.WF≤5478649; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket72 _ _ _ band1LowerTicket72_q2 f seed
                  (by change 5478394≤f.WF; omega) (by change f.WF≤5478649; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w73 : f.WF≤5478905
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket73 _ _ _ band1LowerTicket73_q1 f seed
                  (by change 5478650≤f.WF; omega) (by change f.WF≤5478905; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket73 _ _ _ band1LowerTicket73_q2 f seed
                  (by change 5478650≤f.WF; omega) (by change f.WF≤5478905; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket74 _ _ _ band1LowerTicket74_q1 f seed
                  (by change 5478906≤f.WF; omega) (by change f.WF≤5479161; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket74 _ _ _ band1LowerTicket74_q2 f seed
                  (by change 5478906≤f.WF; omega) (by change f.WF≤5479161; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w77 : f.WF≤5479929
          ·
            by_cases w76 : f.WF≤5479673
            ·
              by_cases w75 : f.WF≤5479417
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket75 _ _ _ band1LowerTicket75_q1 f seed
                    (by change 5479162≤f.WF; omega) (by change f.WF≤5479417; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket75 _ _ _ band1LowerTicket75_q2 f seed
                    (by change 5479162≤f.WF; omega) (by change f.WF≤5479417; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band1LowerTicket76 _ _ _ band1LowerTicket76_q1 f seed
                    (by change 5479418≤f.WF; omega) (by change f.WF≤5479673; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band1LowerTicket76 _ _ _ band1LowerTicket76_q2 f seed
                    (by change 5479418≤f.WF; omega) (by change f.WF≤5479673; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket77 _ _ _ band1LowerTicket77_q1 f seed
                  (by change 5479674≤f.WF; omega) (by change f.WF≤5479929; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket77 _ _ _ band1LowerTicket77_q2 f seed
                  (by change 5479674≤f.WF; omega) (by change f.WF≤5479929; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w78 : f.WF≤5480185
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket78 _ _ _ band1LowerTicket78_q1 f seed
                  (by change 5479930≤f.WF; omega) (by change f.WF≤5480185; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket78 _ _ _ band1LowerTicket78_q2 f seed
                  (by change 5479930≤f.WF; omega) (by change f.WF≤5480185; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band1LowerTicket79 _ _ _ band1LowerTicket79_q1 f seed
                  (by change 5480186≤f.WF; omega) (by change f.WF≤5480441; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band1LowerTicket79 _ _ _ band1LowerTicket79_q2 f seed
                  (by change 5480186≤f.WF; omega) (by change f.WF≤5480441; omega) ncap S P Az deg onF many agree bad forced gap

end ProximityPrize.SubmissionBinaryLower.B6409LargeGap
