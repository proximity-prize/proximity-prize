import ProximityPrize.SubmissionBinaryLower.LargeGapCover6410_Band2A
import ProximityPrize.SubmissionBinaryLower.LargeGapCover6410_Band2B
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6410LargeGap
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

theorem band2_labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤196*q)
    (low : 5242874≤f.WF) (high : f.WF≤5872020)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤14806)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1482028≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,27000≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤199999000000000000*q := by
  by_cases w55 : f.WF≤5517305
  ·
    by_cases w27 : f.WF≤5455865
    ·
      by_cases w13 : f.WF≤5357561
      ·
        by_cases w6 : f.WF≤5300217
        ·
          by_cases w2 : f.WF≤5267449
          ·
            by_cases w0 : f.WF≤5251065
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket0 _ _ _ band2Ticket0_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5251065; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket0 _ _ _ band2Ticket0_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5251065; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w1 : f.WF≤5259257
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket1 _ _ _ band2Ticket1_q1 f seed (by change 5251066≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket1 _ _ _ band2Ticket1_q2 f seed (by change 5251066≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket2 _ _ _ band2Ticket2_q1 f seed (by change 5259258≤f.WF; omega) (by change f.WF≤5267449; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket2 _ _ _ band2Ticket2_q2 f seed (by change 5259258≤f.WF; omega) (by change f.WF≤5267449; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w4 : f.WF≤5283833
            ·
              by_cases w3 : f.WF≤5275641
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket3 _ _ _ band2Ticket3_q1 f seed (by change 5267450≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket3 _ _ _ band2Ticket3_q2 f seed (by change 5267450≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket4 _ _ _ band2Ticket4_q1 f seed (by change 5275642≤f.WF; omega) (by change f.WF≤5283833; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket4 _ _ _ band2Ticket4_q2 f seed (by change 5275642≤f.WF; omega) (by change f.WF≤5283833; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w5 : f.WF≤5292025
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket5 _ _ _ band2Ticket5_q1 f seed (by change 5283834≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket5 _ _ _ band2Ticket5_q2 f seed (by change 5283834≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket6 _ _ _ band2Ticket6_q1 f seed (by change 5292026≤f.WF; omega) (by change f.WF≤5300217; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket6 _ _ _ band2Ticket6_q2 f seed (by change 5292026≤f.WF; omega) (by change f.WF≤5300217; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w9 : f.WF≤5324793
          ·
            by_cases w7 : f.WF≤5308409
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket7 _ _ _ band2Ticket7_q1 f seed (by change 5300218≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket7 _ _ _ band2Ticket7_q2 f seed (by change 5300218≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w8 : f.WF≤5316601
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket8 _ _ _ band2Ticket8_q1 f seed (by change 5308410≤f.WF; omega) (by change f.WF≤5316601; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket8 _ _ _ band2Ticket8_q2 f seed (by change 5308410≤f.WF; omega) (by change f.WF≤5316601; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket9 _ _ _ band2Ticket9_q1 f seed (by change 5316602≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket9 _ _ _ band2Ticket9_q2 f seed (by change 5316602≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w11 : f.WF≤5341177
            ·
              by_cases w10 : f.WF≤5332985
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket10 _ _ _ band2Ticket10_q1 f seed (by change 5324794≤f.WF; omega) (by change f.WF≤5332985; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket10 _ _ _ band2Ticket10_q2 f seed (by change 5324794≤f.WF; omega) (by change f.WF≤5332985; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket11 _ _ _ band2Ticket11_q1 f seed (by change 5332986≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket11 _ _ _ band2Ticket11_q2 f seed (by change 5332986≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w12 : f.WF≤5349369
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket12 _ _ _ band2Ticket12_q1 f seed (by change 5341178≤f.WF; omega) (by change f.WF≤5349369; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket12 _ _ _ band2Ticket12_q2 f seed (by change 5341178≤f.WF; omega) (by change f.WF≤5349369; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket13 _ _ _ band2Ticket13_q1 f seed (by change 5349370≤f.WF; omega) (by change f.WF≤5357561; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket13 _ _ _ band2Ticket13_q2 f seed (by change 5349370≤f.WF; omega) (by change f.WF≤5357561; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases w20 : f.WF≤5414905
        ·
          by_cases w16 : f.WF≤5382137
          ·
            by_cases w14 : f.WF≤5365753
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket14 _ _ _ band2Ticket14_q1 f seed (by change 5357562≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket14 _ _ _ band2Ticket14_q2 f seed (by change 5357562≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w15 : f.WF≤5373945
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket15 _ _ _ band2Ticket15_q1 f seed (by change 5365754≤f.WF; omega) (by change f.WF≤5373945; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket15 _ _ _ band2Ticket15_q2 f seed (by change 5365754≤f.WF; omega) (by change f.WF≤5373945; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket16 _ _ _ band2Ticket16_q1 f seed (by change 5373946≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket16 _ _ _ band2Ticket16_q2 f seed (by change 5373946≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w18 : f.WF≤5398521
            ·
              by_cases w17 : f.WF≤5390329
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket17 _ _ _ band2Ticket17_q1 f seed (by change 5382138≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket17 _ _ _ band2Ticket17_q2 f seed (by change 5382138≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket18 _ _ _ band2Ticket18_q1 f seed (by change 5390330≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket18 _ _ _ band2Ticket18_q2 f seed (by change 5390330≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w19 : f.WF≤5406713
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket19 _ _ _ band2Ticket19_q1 f seed (by change 5398522≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket19 _ _ _ band2Ticket19_q2 f seed (by change 5398522≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket20 _ _ _ band2Ticket20_q1 f seed (by change 5406714≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket20 _ _ _ band2Ticket20_q2 f seed (by change 5406714≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w23 : f.WF≤5439481
          ·
            by_cases w21 : f.WF≤5423097
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket21 _ _ _ band2Ticket21_q1 f seed (by change 5414906≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket21 _ _ _ band2Ticket21_q2 f seed (by change 5414906≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w22 : f.WF≤5431289
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket22 _ _ _ band2Ticket22_q1 f seed (by change 5423098≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket22 _ _ _ band2Ticket22_q2 f seed (by change 5423098≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket23 _ _ _ band2Ticket23_q1 f seed (by change 5431290≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket23 _ _ _ band2Ticket23_q2 f seed (by change 5431290≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w25 : f.WF≤5447673
            ·
              by_cases w24 : f.WF≤5443577
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket24 _ _ _ band2Ticket24_q1 f seed (by change 5439482≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket24 _ _ _ band2Ticket24_q2 f seed (by change 5439482≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket25 _ _ _ band2Ticket25_q1 f seed (by change 5443578≤f.WF; omega) (by change f.WF≤5447673; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket25 _ _ _ band2Ticket25_q2 f seed (by change 5443578≤f.WF; omega) (by change f.WF≤5447673; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w26 : f.WF≤5451769
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket26 _ _ _ band2Ticket26_q1 f seed (by change 5447674≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket26 _ _ _ band2Ticket26_q2 f seed (by change 5447674≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket27 _ _ _ band2Ticket27_q1 f seed (by change 5451770≤f.WF; omega) (by change f.WF≤5455865; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket27 _ _ _ band2Ticket27_q2 f seed (by change 5451770≤f.WF; omega) (by change f.WF≤5455865; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases w41 : f.WF≤5498873
      ·
        by_cases w34 : f.WF≤5484537
        ·
          by_cases w30 : f.WF≤5468153
          ·
            by_cases w28 : f.WF≤5459961
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket28 _ _ _ band2Ticket28_q1 f seed (by change 5455866≤f.WF; omega) (by change f.WF≤5459961; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket28 _ _ _ band2Ticket28_q2 f seed (by change 5455866≤f.WF; omega) (by change f.WF≤5459961; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w29 : f.WF≤5464057
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket29 _ _ _ band2Ticket29_q1 f seed (by change 5459962≤f.WF; omega) (by change f.WF≤5464057; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket29 _ _ _ band2Ticket29_q2 f seed (by change 5459962≤f.WF; omega) (by change f.WF≤5464057; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket30 _ _ _ band2Ticket30_q1 f seed (by change 5464058≤f.WF; omega) (by change f.WF≤5468153; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket30 _ _ _ band2Ticket30_q2 f seed (by change 5464058≤f.WF; omega) (by change f.WF≤5468153; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w32 : f.WF≤5476345
            ·
              by_cases w31 : f.WF≤5472249
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket31 _ _ _ band2Ticket31_q1 f seed (by change 5468154≤f.WF; omega) (by change f.WF≤5472249; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket31 _ _ _ band2Ticket31_q2 f seed (by change 5468154≤f.WF; omega) (by change f.WF≤5472249; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket32 _ _ _ band2Ticket32_q1 f seed (by change 5472250≤f.WF; omega) (by change f.WF≤5476345; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket32 _ _ _ band2Ticket32_q2 f seed (by change 5472250≤f.WF; omega) (by change f.WF≤5476345; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w33 : f.WF≤5480441
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket33 _ _ _ band2Ticket33_q1 f seed (by change 5476346≤f.WF; omega) (by change f.WF≤5480441; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket33 _ _ _ band2Ticket33_q2 f seed (by change 5476346≤f.WF; omega) (by change f.WF≤5480441; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket34 _ _ _ band2Ticket34_q1 f seed (by change 5480442≤f.WF; omega) (by change f.WF≤5484537; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket34 _ _ _ band2Ticket34_q2 f seed (by change 5480442≤f.WF; omega) (by change f.WF≤5484537; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w37 : f.WF≤5490681
          ·
            by_cases w35 : f.WF≤5486585
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket35 _ _ _ band2Ticket35_q1 f seed (by change 5484538≤f.WF; omega) (by change f.WF≤5486585; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket35 _ _ _ band2Ticket35_q2 f seed (by change 5484538≤f.WF; omega) (by change f.WF≤5486585; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w36 : f.WF≤5488633
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket36 _ _ _ band2Ticket36_q1 f seed (by change 5486586≤f.WF; omega) (by change f.WF≤5488633; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket36 _ _ _ band2Ticket36_q2 f seed (by change 5486586≤f.WF; omega) (by change f.WF≤5488633; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket37 _ _ _ band2Ticket37_q1 f seed (by change 5488634≤f.WF; omega) (by change f.WF≤5490681; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket37 _ _ _ band2Ticket37_q2 f seed (by change 5488634≤f.WF; omega) (by change f.WF≤5490681; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w39 : f.WF≤5494777
            ·
              by_cases w38 : f.WF≤5492729
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket38 _ _ _ band2Ticket38_q1 f seed (by change 5490682≤f.WF; omega) (by change f.WF≤5492729; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket38 _ _ _ band2Ticket38_q2 f seed (by change 5490682≤f.WF; omega) (by change f.WF≤5492729; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket39 _ _ _ band2Ticket39_q1 f seed (by change 5492730≤f.WF; omega) (by change f.WF≤5494777; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket39 _ _ _ band2Ticket39_q2 f seed (by change 5492730≤f.WF; omega) (by change f.WF≤5494777; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w40 : f.WF≤5496825
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket40 _ _ _ band2Ticket40_q1 f seed (by change 5494778≤f.WF; omega) (by change f.WF≤5496825; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket40 _ _ _ band2Ticket40_q2 f seed (by change 5494778≤f.WF; omega) (by change f.WF≤5496825; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket41 _ _ _ band2Ticket41_q1 f seed (by change 5496826≤f.WF; omega) (by change f.WF≤5498873; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket41 _ _ _ band2Ticket41_q2 f seed (by change 5496826≤f.WF; omega) (by change f.WF≤5498873; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases w48 : f.WF≤5510137
        ·
          by_cases w44 : f.WF≤5505017
          ·
            by_cases w42 : f.WF≤5500921
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket42 _ _ _ band2Ticket42_q1 f seed (by change 5498874≤f.WF; omega) (by change f.WF≤5500921; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket42 _ _ _ band2Ticket42_q2 f seed (by change 5498874≤f.WF; omega) (by change f.WF≤5500921; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w43 : f.WF≤5502969
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket43 _ _ _ band2Ticket43_q1 f seed (by change 5500922≤f.WF; omega) (by change f.WF≤5502969; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket43 _ _ _ band2Ticket43_q2 f seed (by change 5500922≤f.WF; omega) (by change f.WF≤5502969; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket44 _ _ _ band2Ticket44_q1 f seed (by change 5502970≤f.WF; omega) (by change f.WF≤5505017; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket44 _ _ _ band2Ticket44_q2 f seed (by change 5502970≤f.WF; omega) (by change f.WF≤5505017; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w46 : f.WF≤5508089
            ·
              by_cases w45 : f.WF≤5507065
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket45 _ _ _ band2Ticket45_q1 f seed (by change 5505018≤f.WF; omega) (by change f.WF≤5507065; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket45 _ _ _ band2Ticket45_q2 f seed (by change 5505018≤f.WF; omega) (by change f.WF≤5507065; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket46 _ _ _ band2Ticket46_q1 f seed (by change 5507066≤f.WF; omega) (by change f.WF≤5508089; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket46 _ _ _ band2Ticket46_q2 f seed (by change 5507066≤f.WF; omega) (by change f.WF≤5508089; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w47 : f.WF≤5509113
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket47 _ _ _ band2Ticket47_q1 f seed (by change 5508090≤f.WF; omega) (by change f.WF≤5509113; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket47 _ _ _ band2Ticket47_q2 f seed (by change 5508090≤f.WF; omega) (by change f.WF≤5509113; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket48 _ _ _ band2Ticket48_q1 f seed (by change 5509114≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket48 _ _ _ band2Ticket48_q2 f seed (by change 5509114≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w51 : f.WF≤5513209
          ·
            by_cases w49 : f.WF≤5511161
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket49 _ _ _ band2Ticket49_q1 f seed (by change 5510138≤f.WF; omega) (by change f.WF≤5511161; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket49 _ _ _ band2Ticket49_q2 f seed (by change 5510138≤f.WF; omega) (by change f.WF≤5511161; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w50 : f.WF≤5512185
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket50 _ _ _ band2Ticket50_q1 f seed (by change 5511162≤f.WF; omega) (by change f.WF≤5512185; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket50 _ _ _ band2Ticket50_q2 f seed (by change 5511162≤f.WF; omega) (by change f.WF≤5512185; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket51 _ _ _ band2Ticket51_q1 f seed (by change 5512186≤f.WF; omega) (by change f.WF≤5513209; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket51 _ _ _ band2Ticket51_q2 f seed (by change 5512186≤f.WF; omega) (by change f.WF≤5513209; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w53 : f.WF≤5515257
            ·
              by_cases w52 : f.WF≤5514233
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket52 _ _ _ band2Ticket52_q1 f seed (by change 5513210≤f.WF; omega) (by change f.WF≤5514233; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket52 _ _ _ band2Ticket52_q2 f seed (by change 5513210≤f.WF; omega) (by change f.WF≤5514233; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket53 _ _ _ band2Ticket53_q1 f seed (by change 5514234≤f.WF; omega) (by change f.WF≤5515257; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket53 _ _ _ band2Ticket53_q2 f seed (by change 5514234≤f.WF; omega) (by change f.WF≤5515257; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w54 : f.WF≤5516281
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket54 _ _ _ band2Ticket54_q1 f seed (by change 5515258≤f.WF; omega) (by change f.WF≤5516281; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket54 _ _ _ band2Ticket54_q2 f seed (by change 5515258≤f.WF; omega) (by change f.WF≤5516281; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket55 _ _ _ band2Ticket55_q1 f seed (by change 5516282≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket55 _ _ _ band2Ticket55_q2 f seed (by change 5516282≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases w83 : f.WF≤5649401
    ·
      by_cases w69 : f.WF≤5538809
      ·
        by_cases w62 : f.WF≤5522425
        ·
          by_cases w58 : f.WF≤5519865
          ·
            by_cases w56 : f.WF≤5518329
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket56 _ _ _ band2Ticket56_q1 f seed (by change 5517306≤f.WF; omega) (by change f.WF≤5518329; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket56 _ _ _ band2Ticket56_q2 f seed (by change 5517306≤f.WF; omega) (by change f.WF≤5518329; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w57 : f.WF≤5519353
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket57 _ _ _ band2Ticket57_q1 f seed (by change 5518330≤f.WF; omega) (by change f.WF≤5519353; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket57 _ _ _ band2Ticket57_q2 f seed (by change 5518330≤f.WF; omega) (by change f.WF≤5519353; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket58 _ _ _ band2Ticket58_q1 f seed (by change 5519354≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket58 _ _ _ band2Ticket58_q2 f seed (by change 5519354≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w60 : f.WF≤5520889
            ·
              by_cases w59 : f.WF≤5520377
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket59 _ _ _ band2Ticket59_q1 f seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520377; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket59 _ _ _ band2Ticket59_q2 f seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520377; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket60 _ _ _ band2Ticket60_q1 f seed (by change 5520378≤f.WF; omega) (by change f.WF≤5520889; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket60 _ _ _ band2Ticket60_q2 f seed (by change 5520378≤f.WF; omega) (by change f.WF≤5520889; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w61 : f.WF≤5521401
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket61 _ _ _ band2Ticket61_q1 f seed (by change 5520890≤f.WF; omega) (by change f.WF≤5521401; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket61 _ _ _ band2Ticket61_q2 f seed (by change 5520890≤f.WF; omega) (by change f.WF≤5521401; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket62 _ _ _ band2Ticket62_q1 f seed (by change 5521402≤f.WF; omega) (by change f.WF≤5522425; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket62 _ _ _ band2Ticket62_q2 f seed (by change 5521402≤f.WF; omega) (by change f.WF≤5522425; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w65 : f.WF≤5526521
          ·
            by_cases w63 : f.WF≤5523449
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket63 _ _ _ band2Ticket63_q1 f seed (by change 5522426≤f.WF; omega) (by change f.WF≤5523449; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket63 _ _ _ band2Ticket63_q2 f seed (by change 5522426≤f.WF; omega) (by change f.WF≤5523449; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w64 : f.WF≤5524473
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket64 _ _ _ band2Ticket64_q1 f seed (by change 5523450≤f.WF; omega) (by change f.WF≤5524473; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket64 _ _ _ band2Ticket64_q2 f seed (by change 5523450≤f.WF; omega) (by change f.WF≤5524473; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket65 _ _ _ band2Ticket65_q1 f seed (by change 5524474≤f.WF; omega) (by change f.WF≤5526521; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket65 _ _ _ band2Ticket65_q2 f seed (by change 5524474≤f.WF; omega) (by change f.WF≤5526521; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w67 : f.WF≤5530617
            ·
              by_cases w66 : f.WF≤5528569
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket66 _ _ _ band2Ticket66_q1 f seed (by change 5526522≤f.WF; omega) (by change f.WF≤5528569; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket66 _ _ _ band2Ticket66_q2 f seed (by change 5526522≤f.WF; omega) (by change f.WF≤5528569; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket67 _ _ _ band2Ticket67_q1 f seed (by change 5528570≤f.WF; omega) (by change f.WF≤5530617; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket67 _ _ _ band2Ticket67_q2 f seed (by change 5528570≤f.WF; omega) (by change f.WF≤5530617; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w68 : f.WF≤5534713
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket68 _ _ _ band2Ticket68_q1 f seed (by change 5530618≤f.WF; omega) (by change f.WF≤5534713; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket68 _ _ _ band2Ticket68_q2 f seed (by change 5530618≤f.WF; omega) (by change f.WF≤5534713; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket69 _ _ _ band2Ticket69_q1 f seed (by change 5534714≤f.WF; omega) (by change f.WF≤5538809; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket69 _ _ _ band2Ticket69_q2 f seed (by change 5534714≤f.WF; omega) (by change f.WF≤5538809; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases w76 : f.WF≤5592057
        ·
          by_cases w72 : f.WF≤5559289
          ·
            by_cases w70 : f.WF≤5542905
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket70 _ _ _ band2Ticket70_q1 f seed (by change 5538810≤f.WF; omega) (by change f.WF≤5542905; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket70 _ _ _ band2Ticket70_q2 f seed (by change 5538810≤f.WF; omega) (by change f.WF≤5542905; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w71 : f.WF≤5551097
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket71 _ _ _ band2Ticket71_q1 f seed (by change 5542906≤f.WF; omega) (by change f.WF≤5551097; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket71 _ _ _ band2Ticket71_q2 f seed (by change 5542906≤f.WF; omega) (by change f.WF≤5551097; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket72 _ _ _ band2Ticket72_q1 f seed (by change 5551098≤f.WF; omega) (by change f.WF≤5559289; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket72 _ _ _ band2Ticket72_q2 f seed (by change 5551098≤f.WF; omega) (by change f.WF≤5559289; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w74 : f.WF≤5575673
            ·
              by_cases w73 : f.WF≤5567481
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket73 _ _ _ band2Ticket73_q1 f seed (by change 5559290≤f.WF; omega) (by change f.WF≤5567481; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket73 _ _ _ band2Ticket73_q2 f seed (by change 5559290≤f.WF; omega) (by change f.WF≤5567481; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket74 _ _ _ band2Ticket74_q1 f seed (by change 5567482≤f.WF; omega) (by change f.WF≤5575673; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket74 _ _ _ band2Ticket74_q2 f seed (by change 5567482≤f.WF; omega) (by change f.WF≤5575673; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w75 : f.WF≤5583865
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket75 _ _ _ band2Ticket75_q1 f seed (by change 5575674≤f.WF; omega) (by change f.WF≤5583865; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket75 _ _ _ band2Ticket75_q2 f seed (by change 5575674≤f.WF; omega) (by change f.WF≤5583865; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket76 _ _ _ band2Ticket76_q1 f seed (by change 5583866≤f.WF; omega) (by change f.WF≤5592057; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket76 _ _ _ band2Ticket76_q2 f seed (by change 5583866≤f.WF; omega) (by change f.WF≤5592057; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w79 : f.WF≤5616633
          ·
            by_cases w77 : f.WF≤5600249
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket77 _ _ _ band2Ticket77_q1 f seed (by change 5592058≤f.WF; omega) (by change f.WF≤5600249; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket77 _ _ _ band2Ticket77_q2 f seed (by change 5592058≤f.WF; omega) (by change f.WF≤5600249; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w78 : f.WF≤5608441
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket78 _ _ _ band2Ticket78_q1 f seed (by change 5600250≤f.WF; omega) (by change f.WF≤5608441; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket78 _ _ _ band2Ticket78_q2 f seed (by change 5600250≤f.WF; omega) (by change f.WF≤5608441; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket79 _ _ _ band2Ticket79_q1 f seed (by change 5608442≤f.WF; omega) (by change f.WF≤5616633; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket79 _ _ _ band2Ticket79_q2 f seed (by change 5608442≤f.WF; omega) (by change f.WF≤5616633; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w81 : f.WF≤5633017
            ·
              by_cases w80 : f.WF≤5624825
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket80 _ _ _ band2Ticket80_q1 f seed (by change 5616634≤f.WF; omega) (by change f.WF≤5624825; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket80 _ _ _ band2Ticket80_q2 f seed (by change 5616634≤f.WF; omega) (by change f.WF≤5624825; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket81 _ _ _ band2Ticket81_q1 f seed (by change 5624826≤f.WF; omega) (by change f.WF≤5633017; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket81 _ _ _ band2Ticket81_q2 f seed (by change 5624826≤f.WF; omega) (by change f.WF≤5633017; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w82 : f.WF≤5641209
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket82 _ _ _ band2Ticket82_q1 f seed (by change 5633018≤f.WF; omega) (by change f.WF≤5641209; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket82 _ _ _ band2Ticket82_q2 f seed (by change 5633018≤f.WF; omega) (by change f.WF≤5641209; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket83 _ _ _ band2Ticket83_q1 f seed (by change 5641210≤f.WF; omega) (by change f.WF≤5649401; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket83 _ _ _ band2Ticket83_q2 f seed (by change 5641210≤f.WF; omega) (by change f.WF≤5649401; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases w97 : f.WF≤5764089
      ·
        by_cases w90 : f.WF≤5706745
        ·
          by_cases w86 : f.WF≤5673977
          ·
            by_cases w84 : f.WF≤5657593
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket84 _ _ _ band2Ticket84_q1 f seed (by change 5649402≤f.WF; omega) (by change f.WF≤5657593; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket84 _ _ _ band2Ticket84_q2 f seed (by change 5649402≤f.WF; omega) (by change f.WF≤5657593; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w85 : f.WF≤5665785
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket85 _ _ _ band2Ticket85_q1 f seed (by change 5657594≤f.WF; omega) (by change f.WF≤5665785; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket85 _ _ _ band2Ticket85_q2 f seed (by change 5657594≤f.WF; omega) (by change f.WF≤5665785; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket86 _ _ _ band2Ticket86_q1 f seed (by change 5665786≤f.WF; omega) (by change f.WF≤5673977; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket86 _ _ _ band2Ticket86_q2 f seed (by change 5665786≤f.WF; omega) (by change f.WF≤5673977; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w88 : f.WF≤5690361
            ·
              by_cases w87 : f.WF≤5682169
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket87 _ _ _ band2Ticket87_q1 f seed (by change 5673978≤f.WF; omega) (by change f.WF≤5682169; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket87 _ _ _ band2Ticket87_q2 f seed (by change 5673978≤f.WF; omega) (by change f.WF≤5682169; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket88 _ _ _ band2Ticket88_q1 f seed (by change 5682170≤f.WF; omega) (by change f.WF≤5690361; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket88 _ _ _ band2Ticket88_q2 f seed (by change 5682170≤f.WF; omega) (by change f.WF≤5690361; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w89 : f.WF≤5698553
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket89 _ _ _ band2Ticket89_q1 f seed (by change 5690362≤f.WF; omega) (by change f.WF≤5698553; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket89 _ _ _ band2Ticket89_q2 f seed (by change 5690362≤f.WF; omega) (by change f.WF≤5698553; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket90 _ _ _ band2Ticket90_q1 f seed (by change 5698554≤f.WF; omega) (by change f.WF≤5706745; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket90 _ _ _ band2Ticket90_q2 f seed (by change 5698554≤f.WF; omega) (by change f.WF≤5706745; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w93 : f.WF≤5731321
          ·
            by_cases w91 : f.WF≤5714937
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket91 _ _ _ band2Ticket91_q1 f seed (by change 5706746≤f.WF; omega) (by change f.WF≤5714937; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket91 _ _ _ band2Ticket91_q2 f seed (by change 5706746≤f.WF; omega) (by change f.WF≤5714937; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w92 : f.WF≤5723129
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket92 _ _ _ band2Ticket92_q1 f seed (by change 5714938≤f.WF; omega) (by change f.WF≤5723129; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket92 _ _ _ band2Ticket92_q2 f seed (by change 5714938≤f.WF; omega) (by change f.WF≤5723129; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket93 _ _ _ band2Ticket93_q1 f seed (by change 5723130≤f.WF; omega) (by change f.WF≤5731321; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket93 _ _ _ band2Ticket93_q2 f seed (by change 5723130≤f.WF; omega) (by change f.WF≤5731321; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w95 : f.WF≤5747705
            ·
              by_cases w94 : f.WF≤5739513
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket94 _ _ _ band2Ticket94_q1 f seed (by change 5731322≤f.WF; omega) (by change f.WF≤5739513; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket94 _ _ _ band2Ticket94_q2 f seed (by change 5731322≤f.WF; omega) (by change f.WF≤5739513; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket95 _ _ _ band2Ticket95_q1 f seed (by change 5739514≤f.WF; omega) (by change f.WF≤5747705; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket95 _ _ _ band2Ticket95_q2 f seed (by change 5739514≤f.WF; omega) (by change f.WF≤5747705; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w96 : f.WF≤5755897
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket96 _ _ _ band2Ticket96_q1 f seed (by change 5747706≤f.WF; omega) (by change f.WF≤5755897; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket96 _ _ _ band2Ticket96_q2 f seed (by change 5747706≤f.WF; omega) (by change f.WF≤5755897; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket97 _ _ _ band2Ticket97_q1 f seed (by change 5755898≤f.WF; omega) (by change f.WF≤5764089; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket97 _ _ _ band2Ticket97_q2 f seed (by change 5755898≤f.WF; omega) (by change f.WF≤5764089; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases w104 : f.WF≤5821433
        ·
          by_cases w100 : f.WF≤5788665
          ·
            by_cases w98 : f.WF≤5772281
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket98 _ _ _ band2Ticket98_q1 f seed (by change 5764090≤f.WF; omega) (by change f.WF≤5772281; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket98 _ _ _ band2Ticket98_q2 f seed (by change 5764090≤f.WF; omega) (by change f.WF≤5772281; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w99 : f.WF≤5780473
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket99 _ _ _ band2Ticket99_q1 f seed (by change 5772282≤f.WF; omega) (by change f.WF≤5780473; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket99 _ _ _ band2Ticket99_q2 f seed (by change 5772282≤f.WF; omega) (by change f.WF≤5780473; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket100 _ _ _ band2Ticket100_q1 f seed (by change 5780474≤f.WF; omega) (by change f.WF≤5788665; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket100 _ _ _ band2Ticket100_q2 f seed (by change 5780474≤f.WF; omega) (by change f.WF≤5788665; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w102 : f.WF≤5805049
            ·
              by_cases w101 : f.WF≤5796857
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket101 _ _ _ band2Ticket101_q1 f seed (by change 5788666≤f.WF; omega) (by change f.WF≤5796857; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket101 _ _ _ band2Ticket101_q2 f seed (by change 5788666≤f.WF; omega) (by change f.WF≤5796857; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket102 _ _ _ band2Ticket102_q1 f seed (by change 5796858≤f.WF; omega) (by change f.WF≤5805049; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket102 _ _ _ band2Ticket102_q2 f seed (by change 5796858≤f.WF; omega) (by change f.WF≤5805049; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w103 : f.WF≤5813241
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket103 _ _ _ band2Ticket103_q1 f seed (by change 5805050≤f.WF; omega) (by change f.WF≤5813241; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket103 _ _ _ band2Ticket103_q2 f seed (by change 5805050≤f.WF; omega) (by change f.WF≤5813241; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket104 _ _ _ band2Ticket104_q1 f seed (by change 5813242≤f.WF; omega) (by change f.WF≤5821433; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket104 _ _ _ band2Ticket104_q2 f seed (by change 5813242≤f.WF; omega) (by change f.WF≤5821433; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases w107 : f.WF≤5846009
          ·
            by_cases w105 : f.WF≤5829625
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) band2Ticket105 _ _ _ band2Ticket105_q1 f seed (by change 5821434≤f.WF; omega) (by change f.WF≤5829625; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) band2Ticket105 _ _ _ band2Ticket105_q2 f seed (by change 5821434≤f.WF; omega) (by change f.WF≤5829625; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w106 : f.WF≤5837817
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket106 _ _ _ band2Ticket106_q1 f seed (by change 5829626≤f.WF; omega) (by change f.WF≤5837817; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket106 _ _ _ band2Ticket106_q2 f seed (by change 5829626≤f.WF; omega) (by change f.WF≤5837817; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket107 _ _ _ band2Ticket107_q1 f seed (by change 5837818≤f.WF; omega) (by change f.WF≤5846009; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket107 _ _ _ band2Ticket107_q2 f seed (by change 5837818≤f.WF; omega) (by change f.WF≤5846009; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases w109 : f.WF≤5862393
            ·
              by_cases w108 : f.WF≤5854201
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket108 _ _ _ band2Ticket108_q1 f seed (by change 5846010≤f.WF; omega) (by change f.WF≤5854201; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket108 _ _ _ band2Ticket108_q2 f seed (by change 5846010≤f.WF; omega) (by change f.WF≤5854201; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket109 _ _ _ band2Ticket109_q1 f seed (by change 5854202≤f.WF; omega) (by change f.WF≤5862393; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket109 _ _ _ band2Ticket109_q2 f seed (by change 5854202≤f.WF; omega) (by change f.WF≤5862393; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases w110 : f.WF≤5870585
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket110 _ _ _ band2Ticket110_q1 f seed (by change 5862394≤f.WF; omega) (by change f.WF≤5870585; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket110 _ _ _ band2Ticket110_q2 f seed (by change 5862394≤f.WF; omega) (by change f.WF≤5870585; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) band2Ticket111 _ _ _ band2Ticket111_q1 f seed (by change 5870586≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) band2Ticket111 _ _ _ band2Ticket111_q2 f seed (by change 5870586≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap

end ProximityPrize.SubmissionBinaryLower.B6410LargeGap
