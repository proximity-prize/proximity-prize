import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank00
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank01
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank02
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank03
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank04
import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (BadOn6407)
open B6401FactorBound (cLiftZ G_val)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 5000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem band1OriginalLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5420000)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤21128)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤499990000000000000*q := by
  by_cases h_5409005 : f.WF ≤ 5409005
  ·
    by_cases h_5370962 : f.WF ≤ 5370962
    ·
      by_cases h_5320083 : f.WF ≤ 5320083
      ·
        by_cases h_5278723 : f.WF ≤ 5278723
        ·
          by_cases h_5261728 : f.WF ≤ 5261728
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan0 499990000000000000 _ _ gapPlan0_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5261728; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan0 999980000000000000 _ _ gapPlan0_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5261728; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan1 499990000000000000 _ _ gapPlan1_q1 f seed (by change 5261729≤f.WF; omega) (by change f.WF≤5278723; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan1 999980000000000000 _ _ gapPlan1_q2 f seed (by change 5261729≤f.WF; omega) (by change f.WF≤5278723; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5294018 : f.WF ≤ 5294018
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan2 499990000000000000 _ _ gapPlan2_q1 f seed (by change 5278724≤f.WF; omega) (by change f.WF≤5294018; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan2 999980000000000000 _ _ gapPlan2_q2 f seed (by change 5278724≤f.WF; omega) (by change f.WF≤5294018; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5307760 : f.WF ≤ 5307760
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan3 499990000000000000 _ _ gapPlan3_q1 f seed (by change 5294019≤f.WF; omega) (by change f.WF≤5307760; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan3 999980000000000000 _ _ gapPlan3_q2 f seed (by change 5294019≤f.WF; omega) (by change f.WF≤5307760; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan4 499990000000000000 _ _ gapPlan4_q1 f seed (by change 5307761≤f.WF; omega) (by change f.WF≤5320083; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan4 999980000000000000 _ _ gapPlan4_q2 f seed (by change 5307761≤f.WF; omega) (by change f.WF≤5320083; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5349800 : f.WF ≤ 5349800
        ·
          by_cases h_5331109 : f.WF ≤ 5331109
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan5 499990000000000000 _ _ gapPlan5_q1 f seed (by change 5320084≤f.WF; omega) (by change f.WF≤5331109; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan5 999980000000000000 _ _ gapPlan5_q2 f seed (by change 5320084≤f.WF; omega) (by change f.WF≤5331109; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5340979 : f.WF ≤ 5340979
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan6 499990000000000000 _ _ gapPlan6_q1 f seed (by change 5331110≤f.WF; omega) (by change f.WF≤5340979; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan6 999980000000000000 _ _ gapPlan6_q2 f seed (by change 5331110≤f.WF; omega) (by change f.WF≤5340979; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan7 499990000000000000 _ _ gapPlan7_q1 f seed (by change 5340980≤f.WF; omega) (by change f.WF≤5349800; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan7 999980000000000000 _ _ gapPlan7_q2 f seed (by change 5340980≤f.WF; omega) (by change f.WF≤5349800; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5357668 : f.WF ≤ 5357668
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan8 499990000000000000 _ _ gapPlan8_q1 f seed (by change 5349801≤f.WF; omega) (by change f.WF≤5357668; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan8 999980000000000000 _ _ gapPlan8_q2 f seed (by change 5349801≤f.WF; omega) (by change f.WF≤5357668; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5364709 : f.WF ≤ 5364709
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan9 499990000000000000 _ _ gapPlan9_q1 f seed (by change 5357669≤f.WF; omega) (by change f.WF≤5364709; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan9 999980000000000000 _ _ gapPlan9_q2 f seed (by change 5357669≤f.WF; omega) (by change f.WF≤5364709; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan10 499990000000000000 _ _ gapPlan10_q1 f seed (by change 5364710≤f.WF; omega) (by change f.WF≤5370962; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan10 999980000000000000 _ _ gapPlan10_q2 f seed (by change 5364710≤f.WF; omega) (by change f.WF≤5370962; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5396450 : f.WF ≤ 5396450
      ·
        by_cases h_5385943 : f.WF ≤ 5385943
        ·
          by_cases h_5376543 : f.WF ≤ 5376543
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan11 499990000000000000 _ _ gapPlan11_q1 f seed (by change 5370963≤f.WF; omega) (by change f.WF≤5376543; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan11 999980000000000000 _ _ gapPlan11_q2 f seed (by change 5370963≤f.WF; omega) (by change f.WF≤5376543; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5381517 : f.WF ≤ 5381517
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan12 499990000000000000 _ _ gapPlan12_q1 f seed (by change 5376544≤f.WF; omega) (by change f.WF≤5381517; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan12 999980000000000000 _ _ gapPlan12_q2 f seed (by change 5376544≤f.WF; omega) (by change f.WF≤5381517; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan13 499990000000000000 _ _ gapPlan13_q1 f seed (by change 5381518≤f.WF; omega) (by change f.WF≤5385943; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan13 999980000000000000 _ _ gapPlan13_q2 f seed (by change 5381518≤f.WF; omega) (by change f.WF≤5385943; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5389874 : f.WF ≤ 5389874
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan14 499990000000000000 _ _ gapPlan14_q1 f seed (by change 5385944≤f.WF; omega) (by change f.WF≤5389874; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan14 999980000000000000 _ _ gapPlan14_q2 f seed (by change 5385944≤f.WF; omega) (by change f.WF≤5389874; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5393358 : f.WF ≤ 5393358
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan15 499990000000000000 _ _ gapPlan15_q1 f seed (by change 5389875≤f.WF; omega) (by change f.WF≤5393358; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan15 999980000000000000 _ _ gapPlan15_q2 f seed (by change 5389875≤f.WF; omega) (by change f.WF≤5393358; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan16 499990000000000000 _ _ gapPlan16_q1 f seed (by change 5393359≤f.WF; omega) (by change f.WF≤5396450; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan16 999980000000000000 _ _ gapPlan16_q2 f seed (by change 5393359≤f.WF; omega) (by change f.WF≤5396450; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5403847 : f.WF ≤ 5403847
        ·
          by_cases h_5399217 : f.WF ≤ 5399217
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan17 499990000000000000 _ _ gapPlan17_q1 f seed (by change 5396451≤f.WF; omega) (by change f.WF≤5399217; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan17 999980000000000000 _ _ gapPlan17_q2 f seed (by change 5396451≤f.WF; omega) (by change f.WF≤5399217; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5401661 : f.WF ≤ 5401661
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan18 499990000000000000 _ _ gapPlan18_q1 f seed (by change 5399218≤f.WF; omega) (by change f.WF≤5401661; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan18 999980000000000000 _ _ gapPlan18_q2 f seed (by change 5399218≤f.WF; omega) (by change f.WF≤5401661; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan19 499990000000000000 _ _ gapPlan19_q1 f seed (by change 5401662≤f.WF; omega) (by change f.WF≤5403847; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan19 999980000000000000 _ _ gapPlan19_q2 f seed (by change 5401662≤f.WF; omega) (by change f.WF≤5403847; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5405765 : f.WF ≤ 5405765
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan20 499990000000000000 _ _ gapPlan20_q1 f seed (by change 5403848≤f.WF; omega) (by change f.WF≤5405765; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan20 999980000000000000 _ _ gapPlan20_q2 f seed (by change 5403848≤f.WF; omega) (by change f.WF≤5405765; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5407480 : f.WF ≤ 5407480
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan21 499990000000000000 _ _ gapPlan21_q1 f seed (by change 5405766≤f.WF; omega) (by change f.WF≤5407480; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan21 999980000000000000 _ _ gapPlan21_q2 f seed (by change 5405766≤f.WF; omega) (by change f.WF≤5407480; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan22 499990000000000000 _ _ gapPlan22_q1 f seed (by change 5407481≤f.WF; omega) (by change f.WF≤5409005; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan22 999980000000000000 _ _ gapPlan22_q2 f seed (by change 5407481≤f.WF; omega) (by change f.WF≤5409005; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5417733 : f.WF ≤ 5417733
    ·
      by_cases h_5414353 : f.WF ≤ 5414353
      ·
        by_cases h_5411534 : f.WF ≤ 5411534
        ·
          by_cases h_5410340 : f.WF ≤ 5410340
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan23 499990000000000000 _ _ gapPlan23_q1 f seed (by change 5409006≤f.WF; omega) (by change f.WF≤5410340; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan23 999980000000000000 _ _ gapPlan23_q2 f seed (by change 5409006≤f.WF; omega) (by change f.WF≤5410340; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan24 499990000000000000 _ _ gapPlan24_q1 f seed (by change 5410341≤f.WF; omega) (by change f.WF≤5411534; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan24 999980000000000000 _ _ gapPlan24_q2 f seed (by change 5410341≤f.WF; omega) (by change f.WF≤5411534; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5412607 : f.WF ≤ 5412607
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan25 499990000000000000 _ _ gapPlan25_q1 f seed (by change 5411535≤f.WF; omega) (by change f.WF≤5412607; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan25 999980000000000000 _ _ gapPlan25_q2 f seed (by change 5411535≤f.WF; omega) (by change f.WF≤5412607; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5413539 : f.WF ≤ 5413539
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan26 499990000000000000 _ _ gapPlan26_q1 f seed (by change 5412608≤f.WF; omega) (by change f.WF≤5413539; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan26 999980000000000000 _ _ gapPlan26_q2 f seed (by change 5412608≤f.WF; omega) (by change f.WF≤5413539; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan27 499990000000000000 _ _ gapPlan27_q1 f seed (by change 5413540≤f.WF; omega) (by change f.WF≤5414353; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan27 999980000000000000 _ _ gapPlan27_q2 f seed (by change 5413540≤f.WF; omega) (by change f.WF≤5414353; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5416325 : f.WF ≤ 5416325
        ·
          by_cases h_5415084 : f.WF ≤ 5415084
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan28 499990000000000000 _ _ gapPlan28_q1 f seed (by change 5414354≤f.WF; omega) (by change f.WF≤5415084; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan28 999980000000000000 _ _ gapPlan28_q2 f seed (by change 5414354≤f.WF; omega) (by change f.WF≤5415084; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5415738 : f.WF ≤ 5415738
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan29 499990000000000000 _ _ gapPlan29_q1 f seed (by change 5415085≤f.WF; omega) (by change f.WF≤5415738; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan29 999980000000000000 _ _ gapPlan29_q2 f seed (by change 5415085≤f.WF; omega) (by change f.WF≤5415738; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan30 499990000000000000 _ _ gapPlan30_q1 f seed (by change 5415739≤f.WF; omega) (by change f.WF≤5416325; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan30 999980000000000000 _ _ gapPlan30_q2 f seed (by change 5415739≤f.WF; omega) (by change f.WF≤5416325; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5416852 : f.WF ≤ 5416852
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan31 499990000000000000 _ _ gapPlan31_q1 f seed (by change 5416326≤f.WF; omega) (by change f.WF≤5416852; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan31 999980000000000000 _ _ gapPlan31_q2 f seed (by change 5416326≤f.WF; omega) (by change f.WF≤5416852; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5417326 : f.WF ≤ 5417326
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan32 499990000000000000 _ _ gapPlan32_q1 f seed (by change 5416853≤f.WF; omega) (by change f.WF≤5417326; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan32 999980000000000000 _ _ gapPlan32_q2 f seed (by change 5416853≤f.WF; omega) (by change f.WF≤5417326; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan33 499990000000000000 _ _ gapPlan33_q1 f seed (by change 5417327≤f.WF; omega) (by change f.WF≤5417733; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan33 999980000000000000 _ _ gapPlan33_q2 f seed (by change 5417327≤f.WF; omega) (by change f.WF≤5417733; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5419259 : f.WF ≤ 5419259
      ·
        by_cases h_5418626 : f.WF ≤ 5418626
        ·
          by_cases h_5418075 : f.WF ≤ 5418075
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan34 499990000000000000 _ _ gapPlan34_q1 f seed (by change 5417734≤f.WF; omega) (by change f.WF≤5418075; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan34 999980000000000000 _ _ gapPlan34_q2 f seed (by change 5417734≤f.WF; omega) (by change f.WF≤5418075; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5418365 : f.WF ≤ 5418365
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan35 499990000000000000 _ _ gapPlan35_q1 f seed (by change 5418076≤f.WF; omega) (by change f.WF≤5418365; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan35 999980000000000000 _ _ gapPlan35_q2 f seed (by change 5418076≤f.WF; omega) (by change f.WF≤5418365; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan36 499990000000000000 _ _ gapPlan36_q1 f seed (by change 5418366≤f.WF; omega) (by change f.WF≤5418626; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan36 999980000000000000 _ _ gapPlan36_q2 f seed (by change 5418366≤f.WF; omega) (by change f.WF≤5418626; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5418860 : f.WF ≤ 5418860
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan37 499990000000000000 _ _ gapPlan37_q1 f seed (by change 5418627≤f.WF; omega) (by change f.WF≤5418860; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan37 999980000000000000 _ _ gapPlan37_q2 f seed (by change 5418627≤f.WF; omega) (by change f.WF≤5418860; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5419070 : f.WF ≤ 5419070
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan38 499990000000000000 _ _ gapPlan38_q1 f seed (by change 5418861≤f.WF; omega) (by change f.WF≤5419070; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan38 999980000000000000 _ _ gapPlan38_q2 f seed (by change 5418861≤f.WF; omega) (by change f.WF≤5419070; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan39 499990000000000000 _ _ gapPlan39_q1 f seed (by change 5419071≤f.WF; omega) (by change f.WF≤5419259; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan39 999980000000000000 _ _ gapPlan39_q2 f seed (by change 5419071≤f.WF; omega) (by change f.WF≤5419259; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5419718 : f.WF ≤ 5419718
        ·
          by_cases h_5419429 : f.WF ≤ 5419429
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan40 499990000000000000 _ _ gapPlan40_q1 f seed (by change 5419260≤f.WF; omega) (by change f.WF≤5419429; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan40 999980000000000000 _ _ gapPlan40_q2 f seed (by change 5419260≤f.WF; omega) (by change f.WF≤5419429; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5419581 : f.WF ≤ 5419581
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan41 499990000000000000 _ _ gapPlan41_q1 f seed (by change 5419430≤f.WF; omega) (by change f.WF≤5419581; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan41 999980000000000000 _ _ gapPlan41_q2 f seed (by change 5419430≤f.WF; omega) (by change f.WF≤5419581; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan42 499990000000000000 _ _ gapPlan42_q1 f seed (by change 5419582≤f.WF; omega) (by change f.WF≤5419718; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan42 999980000000000000 _ _ gapPlan42_q2 f seed (by change 5419582≤f.WF; omega) (by change f.WF≤5419718; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5419841 : f.WF ≤ 5419841
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan43 499990000000000000 _ _ gapPlan43_q1 f seed (by change 5419719≤f.WF; omega) (by change f.WF≤5419841; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan43 999980000000000000 _ _ gapPlan43_q2 f seed (by change 5419719≤f.WF; omega) (by change f.WF≤5419841; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5419951 : f.WF ≤ 5419951
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan44 499990000000000000 _ _ gapPlan44_q1 f seed (by change 5419842≤f.WF; omega) (by change f.WF≤5419951; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan44 999980000000000000 _ _ gapPlan44_q2 f seed (by change 5419842≤f.WF; omega) (by change f.WF≤5419951; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan45 499990000000000000 _ _ gapPlan45_q1 f seed (by change 5419952≤f.WF; omega) (by change f.WF≤5420000; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan45 999980000000000000 _ _ gapPlan45_q2 f seed (by change 5419952≤f.WF; omega) (by change f.WF≤5420000; omega) ncap S P Az deg onF many agree bad forced gap

theorem band1OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5420000)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 21128)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases h_5409005 : f.WF ≤ 5409005
  ·
    by_cases h_5370962 : f.WF ≤ 5370962
    ·
      by_cases h_5320083 : f.WF ≤ 5320083
      ·
        by_cases h_5278723 : f.WF ≤ 5278723
        ·
          by_cases h_5261728 : f.WF ≤ 5261728
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan0 _ _ gapPlan0_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5261728; omega) ncap S Az deg onF many agree forced gap).trans gapPlan0_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan1 _ _ gapPlan1_q1 (by decide) f lift seed (by change 5261729≤f.WF; omega) (by change f.WF≤5278723; omega) ncap S Az deg onF many agree forced gap).trans gapPlan1_deg
        ·
          by_cases h_5294018 : f.WF ≤ 5294018
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan2 _ _ gapPlan2_q1 (by decide) f lift seed (by change 5278724≤f.WF; omega) (by change f.WF≤5294018; omega) ncap S Az deg onF many agree forced gap).trans gapPlan2_deg
          ·
            by_cases h_5307760 : f.WF ≤ 5307760
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan3 _ _ gapPlan3_q1 (by decide) f lift seed (by change 5294019≤f.WF; omega) (by change f.WF≤5307760; omega) ncap S Az deg onF many agree forced gap).trans gapPlan3_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan4 _ _ gapPlan4_q1 (by decide) f lift seed (by change 5307761≤f.WF; omega) (by change f.WF≤5320083; omega) ncap S Az deg onF many agree forced gap).trans gapPlan4_deg
      ·
        by_cases h_5349800 : f.WF ≤ 5349800
        ·
          by_cases h_5331109 : f.WF ≤ 5331109
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan5 _ _ gapPlan5_q1 (by decide) f lift seed (by change 5320084≤f.WF; omega) (by change f.WF≤5331109; omega) ncap S Az deg onF many agree forced gap).trans gapPlan5_deg
          ·
            by_cases h_5340979 : f.WF ≤ 5340979
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan6 _ _ gapPlan6_q1 (by decide) f lift seed (by change 5331110≤f.WF; omega) (by change f.WF≤5340979; omega) ncap S Az deg onF many agree forced gap).trans gapPlan6_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan7 _ _ gapPlan7_q1 (by decide) f lift seed (by change 5340980≤f.WF; omega) (by change f.WF≤5349800; omega) ncap S Az deg onF many agree forced gap).trans gapPlan7_deg
        ·
          by_cases h_5357668 : f.WF ≤ 5357668
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan8 _ _ gapPlan8_q1 (by decide) f lift seed (by change 5349801≤f.WF; omega) (by change f.WF≤5357668; omega) ncap S Az deg onF many agree forced gap).trans gapPlan8_deg
          ·
            by_cases h_5364709 : f.WF ≤ 5364709
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan9 _ _ gapPlan9_q1 (by decide) f lift seed (by change 5357669≤f.WF; omega) (by change f.WF≤5364709; omega) ncap S Az deg onF many agree forced gap).trans gapPlan9_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan10 _ _ gapPlan10_q1 (by decide) f lift seed (by change 5364710≤f.WF; omega) (by change f.WF≤5370962; omega) ncap S Az deg onF many agree forced gap).trans gapPlan10_deg
    ·
      by_cases h_5396450 : f.WF ≤ 5396450
      ·
        by_cases h_5385943 : f.WF ≤ 5385943
        ·
          by_cases h_5376543 : f.WF ≤ 5376543
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan11 _ _ gapPlan11_q1 (by decide) f lift seed (by change 5370963≤f.WF; omega) (by change f.WF≤5376543; omega) ncap S Az deg onF many agree forced gap).trans gapPlan11_deg
          ·
            by_cases h_5381517 : f.WF ≤ 5381517
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan12 _ _ gapPlan12_q1 (by decide) f lift seed (by change 5376544≤f.WF; omega) (by change f.WF≤5381517; omega) ncap S Az deg onF many agree forced gap).trans gapPlan12_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan13 _ _ gapPlan13_q1 (by decide) f lift seed (by change 5381518≤f.WF; omega) (by change f.WF≤5385943; omega) ncap S Az deg onF many agree forced gap).trans gapPlan13_deg
        ·
          by_cases h_5389874 : f.WF ≤ 5389874
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan14 _ _ gapPlan14_q1 (by decide) f lift seed (by change 5385944≤f.WF; omega) (by change f.WF≤5389874; omega) ncap S Az deg onF many agree forced gap).trans gapPlan14_deg
          ·
            by_cases h_5393358 : f.WF ≤ 5393358
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan15 _ _ gapPlan15_q1 (by decide) f lift seed (by change 5389875≤f.WF; omega) (by change f.WF≤5393358; omega) ncap S Az deg onF many agree forced gap).trans gapPlan15_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan16 _ _ gapPlan16_q1 (by decide) f lift seed (by change 5393359≤f.WF; omega) (by change f.WF≤5396450; omega) ncap S Az deg onF many agree forced gap).trans gapPlan16_deg
      ·
        by_cases h_5403847 : f.WF ≤ 5403847
        ·
          by_cases h_5399217 : f.WF ≤ 5399217
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan17 _ _ gapPlan17_q1 (by decide) f lift seed (by change 5396451≤f.WF; omega) (by change f.WF≤5399217; omega) ncap S Az deg onF many agree forced gap).trans gapPlan17_deg
          ·
            by_cases h_5401661 : f.WF ≤ 5401661
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan18 _ _ gapPlan18_q1 (by decide) f lift seed (by change 5399218≤f.WF; omega) (by change f.WF≤5401661; omega) ncap S Az deg onF many agree forced gap).trans gapPlan18_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan19 _ _ gapPlan19_q1 (by decide) f lift seed (by change 5401662≤f.WF; omega) (by change f.WF≤5403847; omega) ncap S Az deg onF many agree forced gap).trans gapPlan19_deg
        ·
          by_cases h_5405765 : f.WF ≤ 5405765
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan20 _ _ gapPlan20_q1 (by decide) f lift seed (by change 5403848≤f.WF; omega) (by change f.WF≤5405765; omega) ncap S Az deg onF many agree forced gap).trans gapPlan20_deg
          ·
            by_cases h_5407480 : f.WF ≤ 5407480
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan21 _ _ gapPlan21_q1 (by decide) f lift seed (by change 5405766≤f.WF; omega) (by change f.WF≤5407480; omega) ncap S Az deg onF many agree forced gap).trans gapPlan21_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan22 _ _ gapPlan22_q1 (by decide) f lift seed (by change 5407481≤f.WF; omega) (by change f.WF≤5409005; omega) ncap S Az deg onF many agree forced gap).trans gapPlan22_deg
  ·
    by_cases h_5417733 : f.WF ≤ 5417733
    ·
      by_cases h_5414353 : f.WF ≤ 5414353
      ·
        by_cases h_5411534 : f.WF ≤ 5411534
        ·
          by_cases h_5410340 : f.WF ≤ 5410340
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan23 _ _ gapPlan23_q1 (by decide) f lift seed (by change 5409006≤f.WF; omega) (by change f.WF≤5410340; omega) ncap S Az deg onF many agree forced gap).trans gapPlan23_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan24 _ _ gapPlan24_q1 (by decide) f lift seed (by change 5410341≤f.WF; omega) (by change f.WF≤5411534; omega) ncap S Az deg onF many agree forced gap).trans gapPlan24_deg
        ·
          by_cases h_5412607 : f.WF ≤ 5412607
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan25 _ _ gapPlan25_q1 (by decide) f lift seed (by change 5411535≤f.WF; omega) (by change f.WF≤5412607; omega) ncap S Az deg onF many agree forced gap).trans gapPlan25_deg
          ·
            by_cases h_5413539 : f.WF ≤ 5413539
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan26 _ _ gapPlan26_q1 (by decide) f lift seed (by change 5412608≤f.WF; omega) (by change f.WF≤5413539; omega) ncap S Az deg onF many agree forced gap).trans gapPlan26_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan27 _ _ gapPlan27_q1 (by decide) f lift seed (by change 5413540≤f.WF; omega) (by change f.WF≤5414353; omega) ncap S Az deg onF many agree forced gap).trans gapPlan27_deg
      ·
        by_cases h_5416325 : f.WF ≤ 5416325
        ·
          by_cases h_5415084 : f.WF ≤ 5415084
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan28 _ _ gapPlan28_q1 (by decide) f lift seed (by change 5414354≤f.WF; omega) (by change f.WF≤5415084; omega) ncap S Az deg onF many agree forced gap).trans gapPlan28_deg
          ·
            by_cases h_5415738 : f.WF ≤ 5415738
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan29 _ _ gapPlan29_q1 (by decide) f lift seed (by change 5415085≤f.WF; omega) (by change f.WF≤5415738; omega) ncap S Az deg onF many agree forced gap).trans gapPlan29_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan30 _ _ gapPlan30_q1 (by decide) f lift seed (by change 5415739≤f.WF; omega) (by change f.WF≤5416325; omega) ncap S Az deg onF many agree forced gap).trans gapPlan30_deg
        ·
          by_cases h_5416852 : f.WF ≤ 5416852
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan31 _ _ gapPlan31_q1 (by decide) f lift seed (by change 5416326≤f.WF; omega) (by change f.WF≤5416852; omega) ncap S Az deg onF many agree forced gap).trans gapPlan31_deg
          ·
            by_cases h_5417326 : f.WF ≤ 5417326
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan32 _ _ gapPlan32_q1 (by decide) f lift seed (by change 5416853≤f.WF; omega) (by change f.WF≤5417326; omega) ncap S Az deg onF many agree forced gap).trans gapPlan32_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan33 _ _ gapPlan33_q1 (by decide) f lift seed (by change 5417327≤f.WF; omega) (by change f.WF≤5417733; omega) ncap S Az deg onF many agree forced gap).trans gapPlan33_deg
    ·
      by_cases h_5419259 : f.WF ≤ 5419259
      ·
        by_cases h_5418626 : f.WF ≤ 5418626
        ·
          by_cases h_5418075 : f.WF ≤ 5418075
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan34 _ _ gapPlan34_q1 (by decide) f lift seed (by change 5417734≤f.WF; omega) (by change f.WF≤5418075; omega) ncap S Az deg onF many agree forced gap).trans gapPlan34_deg
          ·
            by_cases h_5418365 : f.WF ≤ 5418365
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan35 _ _ gapPlan35_q1 (by decide) f lift seed (by change 5418076≤f.WF; omega) (by change f.WF≤5418365; omega) ncap S Az deg onF many agree forced gap).trans gapPlan35_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan36 _ _ gapPlan36_q1 (by decide) f lift seed (by change 5418366≤f.WF; omega) (by change f.WF≤5418626; omega) ncap S Az deg onF many agree forced gap).trans gapPlan36_deg
        ·
          by_cases h_5418860 : f.WF ≤ 5418860
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan37 _ _ gapPlan37_q1 (by decide) f lift seed (by change 5418627≤f.WF; omega) (by change f.WF≤5418860; omega) ncap S Az deg onF many agree forced gap).trans gapPlan37_deg
          ·
            by_cases h_5419070 : f.WF ≤ 5419070
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan38 _ _ gapPlan38_q1 (by decide) f lift seed (by change 5418861≤f.WF; omega) (by change f.WF≤5419070; omega) ncap S Az deg onF many agree forced gap).trans gapPlan38_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan39 _ _ gapPlan39_q1 (by decide) f lift seed (by change 5419071≤f.WF; omega) (by change f.WF≤5419259; omega) ncap S Az deg onF many agree forced gap).trans gapPlan39_deg
      ·
        by_cases h_5419718 : f.WF ≤ 5419718
        ·
          by_cases h_5419429 : f.WF ≤ 5419429
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan40 _ _ gapPlan40_q1 (by decide) f lift seed (by change 5419260≤f.WF; omega) (by change f.WF≤5419429; omega) ncap S Az deg onF many agree forced gap).trans gapPlan40_deg
          ·
            by_cases h_5419581 : f.WF ≤ 5419581
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan41 _ _ gapPlan41_q1 (by decide) f lift seed (by change 5419430≤f.WF; omega) (by change f.WF≤5419581; omega) ncap S Az deg onF many agree forced gap).trans gapPlan41_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan42 _ _ gapPlan42_q1 (by decide) f lift seed (by change 5419582≤f.WF; omega) (by change f.WF≤5419718; omega) ncap S Az deg onF many agree forced gap).trans gapPlan42_deg
        ·
          by_cases h_5419841 : f.WF ≤ 5419841
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan43 _ _ gapPlan43_q1 (by decide) f lift seed (by change 5419719≤f.WF; omega) (by change f.WF≤5419841; omega) ncap S Az deg onF many agree forced gap).trans gapPlan43_deg
          ·
            by_cases h_5419951 : f.WF ≤ 5419951
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan44 _ _ gapPlan44_q1 (by decide) f lift seed (by change 5419842≤f.WF; omega) (by change f.WF≤5419951; omega) ncap S Az deg onF many agree forced gap).trans gapPlan44_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan45 _ _ gapPlan45_q1 (by decide) f lift seed (by change 5419952≤f.WF; omega) (by change f.WF≤5420000; omega) ncap S Az deg onF many agree forced gap).trans gapPlan45_deg

theorem band2OriginalLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5872020)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤21128)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,33000≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤199999000000000000*q := by
  by_cases h_5509470 : f.WF ≤ 5509470
  ·
    by_cases h_5455099 : f.WF ≤ 5455099
    ·
      by_cases h_5384531 : f.WF ≤ 5384531
      ·
        by_cases h_5325311 : f.WF ≤ 5325311
        ·
          by_cases h_5273307 : f.WF ≤ 5273307
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan46 199999000000000000 _ _ gapPlan46_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5273307; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan46 399998000000000000 _ _ gapPlan46_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5273307; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5300706 : f.WF ≤ 5300706
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan47 199999000000000000 _ _ gapPlan47_q1 f seed (by change 5273308≤f.WF; omega) (by change f.WF≤5300706; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan47 399998000000000000 _ _ gapPlan47_q2 f seed (by change 5273308≤f.WF; omega) (by change f.WF≤5300706; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan48 199999000000000000 _ _ gapPlan48_q1 f seed (by change 5300707≤f.WF; omega) (by change f.WF≤5325311; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan48 399998000000000000 _ _ gapPlan48_q2 f seed (by change 5300707≤f.WF; omega) (by change f.WF≤5325311; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5347343 : f.WF ≤ 5347343
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan49 199999000000000000 _ _ gapPlan49_q1 f seed (by change 5325312≤f.WF; omega) (by change f.WF≤5347343; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan49 399998000000000000 _ _ gapPlan49_q2 f seed (by change 5325312≤f.WF; omega) (by change f.WF≤5347343; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5367005 : f.WF ≤ 5367005
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan50 199999000000000000 _ _ gapPlan50_q1 f seed (by change 5347344≤f.WF; omega) (by change f.WF≤5367005; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan50 399998000000000000 _ _ gapPlan50_q2 f seed (by change 5347344≤f.WF; omega) (by change f.WF≤5367005; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan51 199999000000000000 _ _ gapPlan51_q1 f seed (by change 5367006≤f.WF; omega) (by change f.WF≤5384531; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan51 399998000000000000 _ _ gapPlan51_q2 f seed (by change 5367006≤f.WF; omega) (by change f.WF≤5384531; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5426176 : f.WF ≤ 5426176
        ·
          by_cases h_5400077 : f.WF ≤ 5400077
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan52 199999000000000000 _ _ gapPlan52_q1 f seed (by change 5384532≤f.WF; omega) (by change f.WF≤5400077; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan52 399998000000000000 _ _ gapPlan52_q2 f seed (by change 5384532≤f.WF; omega) (by change f.WF≤5400077; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5413894 : f.WF ≤ 5413894
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan53 199999000000000000 _ _ gapPlan53_q1 f seed (by change 5400078≤f.WF; omega) (by change f.WF≤5413894; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan53 399998000000000000 _ _ gapPlan53_q2 f seed (by change 5400078≤f.WF; omega) (by change f.WF≤5413894; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan54 199999000000000000 _ _ gapPlan54_q1 f seed (by change 5413895≤f.WF; omega) (by change f.WF≤5426176; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan54 399998000000000000 _ _ gapPlan54_q2 f seed (by change 5413895≤f.WF; omega) (by change f.WF≤5426176; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5436998 : f.WF ≤ 5436998
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan55 199999000000000000 _ _ gapPlan55_q1 f seed (by change 5426177≤f.WF; omega) (by change f.WF≤5436998; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan55 399998000000000000 _ _ gapPlan55_q2 f seed (by change 5426177≤f.WF; omega) (by change f.WF≤5436998; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5446600 : f.WF ≤ 5446600
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan56 199999000000000000 _ _ gapPlan56_q1 f seed (by change 5436999≤f.WF; omega) (by change f.WF≤5446600; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan56 399998000000000000 _ _ gapPlan56_q2 f seed (by change 5436999≤f.WF; omega) (by change f.WF≤5446600; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan57 199999000000000000 _ _ gapPlan57_q1 f seed (by change 5446601≤f.WF; omega) (by change f.WF≤5455099; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan57 399998000000000000 _ _ gapPlan57_q2 f seed (by change 5446601≤f.WF; omega) (by change f.WF≤5455099; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5489405 : f.WF ≤ 5489405
      ·
        by_cases h_5475193 : f.WF ≤ 5475193
        ·
          by_cases h_5462604 : f.WF ≤ 5462604
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan58 199999000000000000 _ _ gapPlan58_q1 f seed (by change 5455100≤f.WF; omega) (by change f.WF≤5462604; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan58 399998000000000000 _ _ gapPlan58_q2 f seed (by change 5455100≤f.WF; omega) (by change f.WF≤5462604; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5469261 : f.WF ≤ 5469261
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan59 199999000000000000 _ _ gapPlan59_q1 f seed (by change 5462605≤f.WF; omega) (by change f.WF≤5469261; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan59 399998000000000000 _ _ gapPlan59_q2 f seed (by change 5462605≤f.WF; omega) (by change f.WF≤5469261; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan60 199999000000000000 _ _ gapPlan60_q1 f seed (by change 5469262≤f.WF; omega) (by change f.WF≤5475193; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan60 399998000000000000 _ _ gapPlan60_q2 f seed (by change 5469262≤f.WF; omega) (by change f.WF≤5475193; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5480464 : f.WF ≤ 5480464
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan61 199999000000000000 _ _ gapPlan61_q1 f seed (by change 5475194≤f.WF; omega) (by change f.WF≤5480464; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan61 399998000000000000 _ _ gapPlan61_q2 f seed (by change 5475194≤f.WF; omega) (by change f.WF≤5480464; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5485180 : f.WF ≤ 5485180
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan62 199999000000000000 _ _ gapPlan62_q1 f seed (by change 5480465≤f.WF; omega) (by change f.WF≤5485180; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan62 399998000000000000 _ _ gapPlan62_q2 f seed (by change 5480465≤f.WF; omega) (by change f.WF≤5485180; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan63 199999000000000000 _ _ gapPlan63_q1 f seed (by change 5485181≤f.WF; omega) (by change f.WF≤5489405; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan63 399998000000000000 _ _ gapPlan63_q2 f seed (by change 5485181≤f.WF; omega) (by change f.WF≤5489405; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5499591 : f.WF ≤ 5499591
        ·
          by_cases h_5493121 : f.WF ≤ 5493121
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan64 199999000000000000 _ _ gapPlan64_q1 f seed (by change 5489406≤f.WF; omega) (by change f.WF≤5493121; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan64 399998000000000000 _ _ gapPlan64_q2 f seed (by change 5489406≤f.WF; omega) (by change f.WF≤5493121; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5496487 : f.WF ≤ 5496487
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan65 199999000000000000 _ _ gapPlan65_q1 f seed (by change 5493122≤f.WF; omega) (by change f.WF≤5496487; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan65 399998000000000000 _ _ gapPlan65_q2 f seed (by change 5493122≤f.WF; omega) (by change f.WF≤5496487; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan66 199999000000000000 _ _ gapPlan66_q1 f seed (by change 5496488≤f.WF; omega) (by change f.WF≤5499591; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan66 399998000000000000 _ _ gapPlan66_q2 f seed (by change 5496488≤f.WF; omega) (by change f.WF≤5499591; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5504958 : f.WF ≤ 5504958
          ·
            by_cases h_5502378 : f.WF ≤ 5502378
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan67 199999000000000000 _ _ gapPlan67_q1 f seed (by change 5499592≤f.WF; omega) (by change f.WF≤5502378; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan67 399998000000000000 _ _ gapPlan67_q2 f seed (by change 5499592≤f.WF; omega) (by change f.WF≤5502378; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan68 199999000000000000 _ _ gapPlan68_q1 f seed (by change 5502379≤f.WF; omega) (by change f.WF≤5504958; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan68 399998000000000000 _ _ gapPlan68_q2 f seed (by change 5502379≤f.WF; omega) (by change f.WF≤5504958; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5507351 : f.WF ≤ 5507351
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan69 199999000000000000 _ _ gapPlan69_q1 f seed (by change 5504959≤f.WF; omega) (by change f.WF≤5507351; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan69 399998000000000000 _ _ gapPlan69_q2 f seed (by change 5504959≤f.WF; omega) (by change f.WF≤5507351; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan70 199999000000000000 _ _ gapPlan70_q1 f seed (by change 5507352≤f.WF; omega) (by change f.WF≤5509470; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan70 399998000000000000 _ _ gapPlan70_q2 f seed (by change 5507352≤f.WF; omega) (by change f.WF≤5509470; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5524457 : f.WF ≤ 5524457
    ·
      by_cases h_5518988 : f.WF ≤ 5518988
      ·
        by_cases h_5514895 : f.WF ≤ 5514895
        ·
          by_cases h_5511435 : f.WF ≤ 5511435
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan71 199999000000000000 _ _ gapPlan71_q1 f seed (by change 5509471≤f.WF; omega) (by change f.WF≤5511435; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan71 399998000000000000 _ _ gapPlan71_q2 f seed (by change 5509471≤f.WF; omega) (by change f.WF≤5511435; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5513257 : f.WF ≤ 5513257
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan72 199999000000000000 _ _ gapPlan72_q1 f seed (by change 5511436≤f.WF; omega) (by change f.WF≤5513257; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan72 399998000000000000 _ _ gapPlan72_q2 f seed (by change 5511436≤f.WF; omega) (by change f.WF≤5513257; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan73 199999000000000000 _ _ gapPlan73_q1 f seed (by change 5513258≤f.WF; omega) (by change f.WF≤5514895; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan73 399998000000000000 _ _ gapPlan73_q2 f seed (by change 5513258≤f.WF; omega) (by change f.WF≤5514895; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5516363 : f.WF ≤ 5516363
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan74 199999000000000000 _ _ gapPlan74_q1 f seed (by change 5514896≤f.WF; omega) (by change f.WF≤5516363; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan74 399998000000000000 _ _ gapPlan74_q2 f seed (by change 5514896≤f.WF; omega) (by change f.WF≤5516363; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5517725 : f.WF ≤ 5517725
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan75 199999000000000000 _ _ gapPlan75_q1 f seed (by change 5516364≤f.WF; omega) (by change f.WF≤5517725; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan75 399998000000000000 _ _ gapPlan75_q2 f seed (by change 5516364≤f.WF; omega) (by change f.WF≤5517725; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan76 199999000000000000 _ _ gapPlan76_q1 f seed (by change 5517726≤f.WF; omega) (by change f.WF≤5518988; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan76 399998000000000000 _ _ gapPlan76_q2 f seed (by change 5517726≤f.WF; omega) (by change f.WF≤5518988; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5522127 : f.WF ≤ 5522127
        ·
          by_cases h_5520159 : f.WF ≤ 5520159
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan77 199999000000000000 _ _ gapPlan77_q1 f seed (by change 5518989≤f.WF; omega) (by change f.WF≤5520159; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan77 399998000000000000 _ _ gapPlan77_q2 f seed (by change 5518989≤f.WF; omega) (by change f.WF≤5520159; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5521209 : f.WF ≤ 5521209
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan78 199999000000000000 _ _ gapPlan78_q1 f seed (by change 5520160≤f.WF; omega) (by change f.WF≤5521209; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan78 399998000000000000 _ _ gapPlan78_q2 f seed (by change 5520160≤f.WF; omega) (by change f.WF≤5521209; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan79 199999000000000000 _ _ gapPlan79_q1 f seed (by change 5521210≤f.WF; omega) (by change f.WF≤5522127; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan79 399998000000000000 _ _ gapPlan79_q2 f seed (by change 5521210≤f.WF; omega) (by change f.WF≤5522127; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5522963 : f.WF ≤ 5522963
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan80 199999000000000000 _ _ gapPlan80_q1 f seed (by change 5522128≤f.WF; omega) (by change f.WF≤5522963; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan80 399998000000000000 _ _ gapPlan80_q2 f seed (by change 5522128≤f.WF; omega) (by change f.WF≤5522963; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5523738 : f.WF ≤ 5523738
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan81 199999000000000000 _ _ gapPlan81_q1 f seed (by change 5522964≤f.WF; omega) (by change f.WF≤5523738; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan81 399998000000000000 _ _ gapPlan81_q2 f seed (by change 5522964≤f.WF; omega) (by change f.WF≤5523738; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan82 199999000000000000 _ _ gapPlan82_q1 f seed (by change 5523739≤f.WF; omega) (by change f.WF≤5524457; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan82 399998000000000000 _ _ gapPlan82_q2 f seed (by change 5523739≤f.WF; omega) (by change f.WF≤5524457; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5529252 : f.WF ≤ 5529252
      ·
        by_cases h_5526315 : f.WF ≤ 5526315
        ·
          by_cases h_5525124 : f.WF ≤ 5525124
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan83 199999000000000000 _ _ gapPlan83_q1 f seed (by change 5524458≤f.WF; omega) (by change f.WF≤5525124; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan83 399998000000000000 _ _ gapPlan83_q2 f seed (by change 5524458≤f.WF; omega) (by change f.WF≤5525124; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5525742 : f.WF ≤ 5525742
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan84 199999000000000000 _ _ gapPlan84_q1 f seed (by change 5525125≤f.WF; omega) (by change f.WF≤5525742; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan84 399998000000000000 _ _ gapPlan84_q2 f seed (by change 5525125≤f.WF; omega) (by change f.WF≤5525742; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan85 199999000000000000 _ _ gapPlan85_q1 f seed (by change 5525743≤f.WF; omega) (by change f.WF≤5526315; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan85 399998000000000000 _ _ gapPlan85_q2 f seed (by change 5525743≤f.WF; omega) (by change f.WF≤5526315; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5526968 : f.WF ≤ 5526968
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan86 199999000000000000 _ _ gapPlan86_q1 f seed (by change 5526316≤f.WF; omega) (by change f.WF≤5526968; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan86 399998000000000000 _ _ gapPlan86_q2 f seed (by change 5526316≤f.WF; omega) (by change f.WF≤5526968; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5527905 : f.WF ≤ 5527905
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan87 199999000000000000 _ _ gapPlan87_q1 f seed (by change 5526969≤f.WF; omega) (by change f.WF≤5527905; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan87 399998000000000000 _ _ gapPlan87_q2 f seed (by change 5526969≤f.WF; omega) (by change f.WF≤5527905; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan88 199999000000000000 _ _ gapPlan88_q1 f seed (by change 5527906≤f.WF; omega) (by change f.WF≤5529252; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan88 399998000000000000 _ _ gapPlan88_q2 f seed (by change 5527906≤f.WF; omega) (by change f.WF≤5529252; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5537969 : f.WF ≤ 5537969
        ·
          by_cases h_5531188 : f.WF ≤ 5531188
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan89 199999000000000000 _ _ gapPlan89_q1 f seed (by change 5529253≤f.WF; omega) (by change f.WF≤5531188; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan89 399998000000000000 _ _ gapPlan89_q2 f seed (by change 5529253≤f.WF; omega) (by change f.WF≤5531188; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5533970 : f.WF ≤ 5533970
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan90 199999000000000000 _ _ gapPlan90_q1 f seed (by change 5531189≤f.WF; omega) (by change f.WF≤5533970; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan90 399998000000000000 _ _ gapPlan90_q2 f seed (by change 5531189≤f.WF; omega) (by change f.WF≤5533970; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan91 199999000000000000 _ _ gapPlan91_q1 f seed (by change 5533971≤f.WF; omega) (by change f.WF≤5537969; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan91 399998000000000000 _ _ gapPlan91_q2 f seed (by change 5533971≤f.WF; omega) (by change f.WF≤5537969; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5551979 : f.WF ≤ 5551979
          ·
            by_cases h_5543717 : f.WF ≤ 5543717
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan92 199999000000000000 _ _ gapPlan92_q1 f seed (by change 5537970≤f.WF; omega) (by change f.WF≤5543717; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan92 399998000000000000 _ _ gapPlan92_q2 f seed (by change 5537970≤f.WF; omega) (by change f.WF≤5543717; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan93 199999000000000000 _ _ gapPlan93_q1 f seed (by change 5543718≤f.WF; omega) (by change f.WF≤5551979; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan93 399998000000000000 _ _ gapPlan93_q2 f seed (by change 5543718≤f.WF; omega) (by change f.WF≤5551979; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5563854 : f.WF ≤ 5563854
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan94 199999000000000000 _ _ gapPlan94_q1 f seed (by change 5551980≤f.WF; omega) (by change f.WF≤5563854; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan94 399998000000000000 _ _ gapPlan94_q2 f seed (by change 5551980≤f.WF; omega) (by change f.WF≤5563854; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan95 199999000000000000 _ _ gapPlan95_q1 f seed (by change 5563855≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan95 399998000000000000 _ _ gapPlan95_q2 f seed (by change 5563855≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap

theorem band2OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 21128)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 33000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases h_5509470 : f.WF ≤ 5509470
  ·
    by_cases h_5455099 : f.WF ≤ 5455099
    ·
      by_cases h_5384531 : f.WF ≤ 5384531
      ·
        by_cases h_5325311 : f.WF ≤ 5325311
        ·
          by_cases h_5273307 : f.WF ≤ 5273307
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan46 _ _ gapPlan46_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5273307; omega) ncap S Az deg onF many agree forced gap).trans gapPlan46_deg
          ·
            by_cases h_5300706 : f.WF ≤ 5300706
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan47 _ _ gapPlan47_q1 (by decide) f lift seed (by change 5273308≤f.WF; omega) (by change f.WF≤5300706; omega) ncap S Az deg onF many agree forced gap).trans gapPlan47_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan48 _ _ gapPlan48_q1 (by decide) f lift seed (by change 5300707≤f.WF; omega) (by change f.WF≤5325311; omega) ncap S Az deg onF many agree forced gap).trans gapPlan48_deg
        ·
          by_cases h_5347343 : f.WF ≤ 5347343
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan49 _ _ gapPlan49_q1 (by decide) f lift seed (by change 5325312≤f.WF; omega) (by change f.WF≤5347343; omega) ncap S Az deg onF many agree forced gap).trans gapPlan49_deg
          ·
            by_cases h_5367005 : f.WF ≤ 5367005
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan50 _ _ gapPlan50_q1 (by decide) f lift seed (by change 5347344≤f.WF; omega) (by change f.WF≤5367005; omega) ncap S Az deg onF many agree forced gap).trans gapPlan50_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan51 _ _ gapPlan51_q1 (by decide) f lift seed (by change 5367006≤f.WF; omega) (by change f.WF≤5384531; omega) ncap S Az deg onF many agree forced gap).trans gapPlan51_deg
      ·
        by_cases h_5426176 : f.WF ≤ 5426176
        ·
          by_cases h_5400077 : f.WF ≤ 5400077
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan52 _ _ gapPlan52_q1 (by decide) f lift seed (by change 5384532≤f.WF; omega) (by change f.WF≤5400077; omega) ncap S Az deg onF many agree forced gap).trans gapPlan52_deg
          ·
            by_cases h_5413894 : f.WF ≤ 5413894
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan53 _ _ gapPlan53_q1 (by decide) f lift seed (by change 5400078≤f.WF; omega) (by change f.WF≤5413894; omega) ncap S Az deg onF many agree forced gap).trans gapPlan53_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan54 _ _ gapPlan54_q1 (by decide) f lift seed (by change 5413895≤f.WF; omega) (by change f.WF≤5426176; omega) ncap S Az deg onF many agree forced gap).trans gapPlan54_deg
        ·
          by_cases h_5436998 : f.WF ≤ 5436998
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan55 _ _ gapPlan55_q1 (by decide) f lift seed (by change 5426177≤f.WF; omega) (by change f.WF≤5436998; omega) ncap S Az deg onF many agree forced gap).trans gapPlan55_deg
          ·
            by_cases h_5446600 : f.WF ≤ 5446600
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan56 _ _ gapPlan56_q1 (by decide) f lift seed (by change 5436999≤f.WF; omega) (by change f.WF≤5446600; omega) ncap S Az deg onF many agree forced gap).trans gapPlan56_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan57 _ _ gapPlan57_q1 (by decide) f lift seed (by change 5446601≤f.WF; omega) (by change f.WF≤5455099; omega) ncap S Az deg onF many agree forced gap).trans gapPlan57_deg
    ·
      by_cases h_5489405 : f.WF ≤ 5489405
      ·
        by_cases h_5475193 : f.WF ≤ 5475193
        ·
          by_cases h_5462604 : f.WF ≤ 5462604
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan58 _ _ gapPlan58_q1 (by decide) f lift seed (by change 5455100≤f.WF; omega) (by change f.WF≤5462604; omega) ncap S Az deg onF many agree forced gap).trans gapPlan58_deg
          ·
            by_cases h_5469261 : f.WF ≤ 5469261
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan59 _ _ gapPlan59_q1 (by decide) f lift seed (by change 5462605≤f.WF; omega) (by change f.WF≤5469261; omega) ncap S Az deg onF many agree forced gap).trans gapPlan59_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan60 _ _ gapPlan60_q1 (by decide) f lift seed (by change 5469262≤f.WF; omega) (by change f.WF≤5475193; omega) ncap S Az deg onF many agree forced gap).trans gapPlan60_deg
        ·
          by_cases h_5480464 : f.WF ≤ 5480464
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan61 _ _ gapPlan61_q1 (by decide) f lift seed (by change 5475194≤f.WF; omega) (by change f.WF≤5480464; omega) ncap S Az deg onF many agree forced gap).trans gapPlan61_deg
          ·
            by_cases h_5485180 : f.WF ≤ 5485180
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan62 _ _ gapPlan62_q1 (by decide) f lift seed (by change 5480465≤f.WF; omega) (by change f.WF≤5485180; omega) ncap S Az deg onF many agree forced gap).trans gapPlan62_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan63 _ _ gapPlan63_q1 (by decide) f lift seed (by change 5485181≤f.WF; omega) (by change f.WF≤5489405; omega) ncap S Az deg onF many agree forced gap).trans gapPlan63_deg
      ·
        by_cases h_5499591 : f.WF ≤ 5499591
        ·
          by_cases h_5493121 : f.WF ≤ 5493121
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan64 _ _ gapPlan64_q1 (by decide) f lift seed (by change 5489406≤f.WF; omega) (by change f.WF≤5493121; omega) ncap S Az deg onF many agree forced gap).trans gapPlan64_deg
          ·
            by_cases h_5496487 : f.WF ≤ 5496487
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan65 _ _ gapPlan65_q1 (by decide) f lift seed (by change 5493122≤f.WF; omega) (by change f.WF≤5496487; omega) ncap S Az deg onF many agree forced gap).trans gapPlan65_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan66 _ _ gapPlan66_q1 (by decide) f lift seed (by change 5496488≤f.WF; omega) (by change f.WF≤5499591; omega) ncap S Az deg onF many agree forced gap).trans gapPlan66_deg
        ·
          by_cases h_5504958 : f.WF ≤ 5504958
          ·
            by_cases h_5502378 : f.WF ≤ 5502378
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan67 _ _ gapPlan67_q1 (by decide) f lift seed (by change 5499592≤f.WF; omega) (by change f.WF≤5502378; omega) ncap S Az deg onF many agree forced gap).trans gapPlan67_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan68 _ _ gapPlan68_q1 (by decide) f lift seed (by change 5502379≤f.WF; omega) (by change f.WF≤5504958; omega) ncap S Az deg onF many agree forced gap).trans gapPlan68_deg
          ·
            by_cases h_5507351 : f.WF ≤ 5507351
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan69 _ _ gapPlan69_q1 (by decide) f lift seed (by change 5504959≤f.WF; omega) (by change f.WF≤5507351; omega) ncap S Az deg onF many agree forced gap).trans gapPlan69_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan70 _ _ gapPlan70_q1 (by decide) f lift seed (by change 5507352≤f.WF; omega) (by change f.WF≤5509470; omega) ncap S Az deg onF many agree forced gap).trans gapPlan70_deg
  ·
    by_cases h_5524457 : f.WF ≤ 5524457
    ·
      by_cases h_5518988 : f.WF ≤ 5518988
      ·
        by_cases h_5514895 : f.WF ≤ 5514895
        ·
          by_cases h_5511435 : f.WF ≤ 5511435
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan71 _ _ gapPlan71_q1 (by decide) f lift seed (by change 5509471≤f.WF; omega) (by change f.WF≤5511435; omega) ncap S Az deg onF many agree forced gap).trans gapPlan71_deg
          ·
            by_cases h_5513257 : f.WF ≤ 5513257
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan72 _ _ gapPlan72_q1 (by decide) f lift seed (by change 5511436≤f.WF; omega) (by change f.WF≤5513257; omega) ncap S Az deg onF many agree forced gap).trans gapPlan72_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan73 _ _ gapPlan73_q1 (by decide) f lift seed (by change 5513258≤f.WF; omega) (by change f.WF≤5514895; omega) ncap S Az deg onF many agree forced gap).trans gapPlan73_deg
        ·
          by_cases h_5516363 : f.WF ≤ 5516363
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan74 _ _ gapPlan74_q1 (by decide) f lift seed (by change 5514896≤f.WF; omega) (by change f.WF≤5516363; omega) ncap S Az deg onF many agree forced gap).trans gapPlan74_deg
          ·
            by_cases h_5517725 : f.WF ≤ 5517725
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan75 _ _ gapPlan75_q1 (by decide) f lift seed (by change 5516364≤f.WF; omega) (by change f.WF≤5517725; omega) ncap S Az deg onF many agree forced gap).trans gapPlan75_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan76 _ _ gapPlan76_q1 (by decide) f lift seed (by change 5517726≤f.WF; omega) (by change f.WF≤5518988; omega) ncap S Az deg onF many agree forced gap).trans gapPlan76_deg
      ·
        by_cases h_5522127 : f.WF ≤ 5522127
        ·
          by_cases h_5520159 : f.WF ≤ 5520159
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan77 _ _ gapPlan77_q1 (by decide) f lift seed (by change 5518989≤f.WF; omega) (by change f.WF≤5520159; omega) ncap S Az deg onF many agree forced gap).trans gapPlan77_deg
          ·
            by_cases h_5521209 : f.WF ≤ 5521209
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan78 _ _ gapPlan78_q1 (by decide) f lift seed (by change 5520160≤f.WF; omega) (by change f.WF≤5521209; omega) ncap S Az deg onF many agree forced gap).trans gapPlan78_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan79 _ _ gapPlan79_q1 (by decide) f lift seed (by change 5521210≤f.WF; omega) (by change f.WF≤5522127; omega) ncap S Az deg onF many agree forced gap).trans gapPlan79_deg
        ·
          by_cases h_5522963 : f.WF ≤ 5522963
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan80 _ _ gapPlan80_q1 (by decide) f lift seed (by change 5522128≤f.WF; omega) (by change f.WF≤5522963; omega) ncap S Az deg onF many agree forced gap).trans gapPlan80_deg
          ·
            by_cases h_5523738 : f.WF ≤ 5523738
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan81 _ _ gapPlan81_q1 (by decide) f lift seed (by change 5522964≤f.WF; omega) (by change f.WF≤5523738; omega) ncap S Az deg onF many agree forced gap).trans gapPlan81_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan82 _ _ gapPlan82_q1 (by decide) f lift seed (by change 5523739≤f.WF; omega) (by change f.WF≤5524457; omega) ncap S Az deg onF many agree forced gap).trans gapPlan82_deg
    ·
      by_cases h_5529252 : f.WF ≤ 5529252
      ·
        by_cases h_5526315 : f.WF ≤ 5526315
        ·
          by_cases h_5525124 : f.WF ≤ 5525124
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan83 _ _ gapPlan83_q1 (by decide) f lift seed (by change 5524458≤f.WF; omega) (by change f.WF≤5525124; omega) ncap S Az deg onF many agree forced gap).trans gapPlan83_deg
          ·
            by_cases h_5525742 : f.WF ≤ 5525742
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan84 _ _ gapPlan84_q1 (by decide) f lift seed (by change 5525125≤f.WF; omega) (by change f.WF≤5525742; omega) ncap S Az deg onF many agree forced gap).trans gapPlan84_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan85 _ _ gapPlan85_q1 (by decide) f lift seed (by change 5525743≤f.WF; omega) (by change f.WF≤5526315; omega) ncap S Az deg onF many agree forced gap).trans gapPlan85_deg
        ·
          by_cases h_5526968 : f.WF ≤ 5526968
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan86 _ _ gapPlan86_q1 (by decide) f lift seed (by change 5526316≤f.WF; omega) (by change f.WF≤5526968; omega) ncap S Az deg onF many agree forced gap).trans gapPlan86_deg
          ·
            by_cases h_5527905 : f.WF ≤ 5527905
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan87 _ _ gapPlan87_q1 (by decide) f lift seed (by change 5526969≤f.WF; omega) (by change f.WF≤5527905; omega) ncap S Az deg onF many agree forced gap).trans gapPlan87_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan88 _ _ gapPlan88_q1 (by decide) f lift seed (by change 5527906≤f.WF; omega) (by change f.WF≤5529252; omega) ncap S Az deg onF many agree forced gap).trans gapPlan88_deg
      ·
        by_cases h_5537969 : f.WF ≤ 5537969
        ·
          by_cases h_5531188 : f.WF ≤ 5531188
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan89 _ _ gapPlan89_q1 (by decide) f lift seed (by change 5529253≤f.WF; omega) (by change f.WF≤5531188; omega) ncap S Az deg onF many agree forced gap).trans gapPlan89_deg
          ·
            by_cases h_5533970 : f.WF ≤ 5533970
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan90 _ _ gapPlan90_q1 (by decide) f lift seed (by change 5531189≤f.WF; omega) (by change f.WF≤5533970; omega) ncap S Az deg onF many agree forced gap).trans gapPlan90_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan91 _ _ gapPlan91_q1 (by decide) f lift seed (by change 5533971≤f.WF; omega) (by change f.WF≤5537969; omega) ncap S Az deg onF many agree forced gap).trans gapPlan91_deg
        ·
          by_cases h_5551979 : f.WF ≤ 5551979
          ·
            by_cases h_5543717 : f.WF ≤ 5543717
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan92 _ _ gapPlan92_q1 (by decide) f lift seed (by change 5537970≤f.WF; omega) (by change f.WF≤5543717; omega) ncap S Az deg onF many agree forced gap).trans gapPlan92_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan93 _ _ gapPlan93_q1 (by decide) f lift seed (by change 5543718≤f.WF; omega) (by change f.WF≤5551979; omega) ncap S Az deg onF many agree forced gap).trans gapPlan93_deg
          ·
            by_cases h_5563854 : f.WF ≤ 5563854
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan94 _ _ gapPlan94_q1 (by decide) f lift seed (by change 5551980≤f.WF; omega) (by change f.WF≤5563854; omega) ncap S Az deg onF many agree forced gap).trans gapPlan94_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan95 _ _ gapPlan95_q1 (by decide) f lift seed (by change 5563855≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S Az deg onF many agree forced gap).trans gapPlan95_deg

end ProximityPrize.SubmissionBinaryLower.B6412GapBank
