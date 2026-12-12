import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank00
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank01
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank02
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank03
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank04
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank05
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
set_option maxHeartbeats 4000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem band1OriginalLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5427000)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤19846)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481707≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤499990000000000000*q := by
  by_cases h_5410225 : f.WF ≤ 5410225
  ·
    by_cases h_5369849 : f.WF ≤ 5369849
    ·
      by_cases h_5328889 : f.WF ≤ 5328889
      ·
        by_cases h_5292025 : f.WF ≤ 5292025
        ·
          by_cases h_5259257 : f.WF ≤ 5259257
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan0 499990000000000000 _ _ gapPlan0_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan0 999980000000000000 _ _ gapPlan0_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5275641 : f.WF ≤ 5275641
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan1 499990000000000000 _ _ gapPlan1_q1 f seed (by change 5259258≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan1 999980000000000000 _ _ gapPlan1_q2 f seed (by change 5259258≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan2 499990000000000000 _ _ gapPlan2_q1 f seed (by change 5275642≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan2 999980000000000000 _ _ gapPlan2_q2 f seed (by change 5275642≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5304313 : f.WF ≤ 5304313
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan3 499990000000000000 _ _ gapPlan3_q1 f seed (by change 5292026≤f.WF; omega) (by change f.WF≤5304313; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan3 999980000000000000 _ _ gapPlan3_q2 f seed (by change 5292026≤f.WF; omega) (by change f.WF≤5304313; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5316601 : f.WF ≤ 5316601
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan4 499990000000000000 _ _ gapPlan4_q1 f seed (by change 5304314≤f.WF; omega) (by change f.WF≤5316601; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan4 999980000000000000 _ _ gapPlan4_q2 f seed (by change 5304314≤f.WF; omega) (by change f.WF≤5316601; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan5 499990000000000000 _ _ gapPlan5_q1 f seed (by change 5316602≤f.WF; omega) (by change f.WF≤5328889; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan5 999980000000000000 _ _ gapPlan5_q2 f seed (by change 5316602≤f.WF; omega) (by change f.WF≤5328889; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5353465 : f.WF ≤ 5353465
        ·
          by_cases h_5337081 : f.WF ≤ 5337081
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan6 499990000000000000 _ _ gapPlan6_q1 f seed (by change 5328890≤f.WF; omega) (by change f.WF≤5337081; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan6 999980000000000000 _ _ gapPlan6_q2 f seed (by change 5328890≤f.WF; omega) (by change f.WF≤5337081; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5345273 : f.WF ≤ 5345273
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan7 499990000000000000 _ _ gapPlan7_q1 f seed (by change 5337082≤f.WF; omega) (by change f.WF≤5345273; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan7 999980000000000000 _ _ gapPlan7_q2 f seed (by change 5337082≤f.WF; omega) (by change f.WF≤5345273; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan8 499990000000000000 _ _ gapPlan8_q1 f seed (by change 5345274≤f.WF; omega) (by change f.WF≤5353465; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan8 999980000000000000 _ _ gapPlan8_q2 f seed (by change 5345274≤f.WF; omega) (by change f.WF≤5353465; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5361657 : f.WF ≤ 5361657
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan9 499990000000000000 _ _ gapPlan9_q1 f seed (by change 5353466≤f.WF; omega) (by change f.WF≤5361657; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan9 999980000000000000 _ _ gapPlan9_q2 f seed (by change 5353466≤f.WF; omega) (by change f.WF≤5361657; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5365753 : f.WF ≤ 5365753
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan10 499990000000000000 _ _ gapPlan10_q1 f seed (by change 5361658≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan10 999980000000000000 _ _ gapPlan10_q2 f seed (by change 5361658≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan11 499990000000000000 _ _ gapPlan11_q1 f seed (by change 5365754≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan11 999980000000000000 _ _ gapPlan11_q2 f seed (by change 5365754≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5396473 : f.WF ≤ 5396473
      ·
        by_cases h_5385209 : f.WF ≤ 5385209
        ·
          by_cases h_5375993 : f.WF ≤ 5375993
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan12 499990000000000000 _ _ gapPlan12_q1 f seed (by change 5369850≤f.WF; omega) (by change f.WF≤5375993; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan12 999980000000000000 _ _ gapPlan12_q2 f seed (by change 5369850≤f.WF; omega) (by change f.WF≤5375993; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5382137 : f.WF ≤ 5382137
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan13 499990000000000000 _ _ gapPlan13_q1 f seed (by change 5375994≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan13 999980000000000000 _ _ gapPlan13_q2 f seed (by change 5375994≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan14 499990000000000000 _ _ gapPlan14_q1 f seed (by change 5382138≤f.WF; omega) (by change f.WF≤5385209; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan14 999980000000000000 _ _ gapPlan14_q2 f seed (by change 5382138≤f.WF; omega) (by change f.WF≤5385209; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5388281 : f.WF ≤ 5388281
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan15 499990000000000000 _ _ gapPlan15_q1 f seed (by change 5385210≤f.WF; omega) (by change f.WF≤5388281; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan15 999980000000000000 _ _ gapPlan15_q2 f seed (by change 5385210≤f.WF; omega) (by change f.WF≤5388281; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5392377 : f.WF ≤ 5392377
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan16 499990000000000000 _ _ gapPlan16_q1 f seed (by change 5388282≤f.WF; omega) (by change f.WF≤5392377; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan16 999980000000000000 _ _ gapPlan16_q2 f seed (by change 5388282≤f.WF; omega) (by change f.WF≤5392377; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan17 499990000000000000 _ _ gapPlan17_q1 f seed (by change 5392378≤f.WF; omega) (by change f.WF≤5396473; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan17 999980000000000000 _ _ gapPlan17_q2 f seed (by change 5392378≤f.WF; omega) (by change f.WF≤5396473; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5402617 : f.WF ≤ 5402617
        ·
          by_cases h_5398521 : f.WF ≤ 5398521
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan18 499990000000000000 _ _ gapPlan18_q1 f seed (by change 5396474≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan18 999980000000000000 _ _ gapPlan18_q2 f seed (by change 5396474≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5400569 : f.WF ≤ 5400569
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan19 499990000000000000 _ _ gapPlan19_q1 f seed (by change 5398522≤f.WF; omega) (by change f.WF≤5400569; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan19 999980000000000000 _ _ gapPlan19_q2 f seed (by change 5398522≤f.WF; omega) (by change f.WF≤5400569; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan20 499990000000000000 _ _ gapPlan20_q1 f seed (by change 5400570≤f.WF; omega) (by change f.WF≤5402617; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan20 999980000000000000 _ _ gapPlan20_q2 f seed (by change 5400570≤f.WF; omega) (by change f.WF≤5402617; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5406713 : f.WF ≤ 5406713
          ·
            by_cases h_5404665 : f.WF ≤ 5404665
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan21 499990000000000000 _ _ gapPlan21_q1 f seed (by change 5402618≤f.WF; omega) (by change f.WF≤5404665; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan21 999980000000000000 _ _ gapPlan21_q2 f seed (by change 5402618≤f.WF; omega) (by change f.WF≤5404665; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan22 499990000000000000 _ _ gapPlan22_q1 f seed (by change 5404666≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan22 999980000000000000 _ _ gapPlan22_q2 f seed (by change 5404666≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5408761 : f.WF ≤ 5408761
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan23 499990000000000000 _ _ gapPlan23_q1 f seed (by change 5406714≤f.WF; omega) (by change f.WF≤5408761; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan23 999980000000000000 _ _ gapPlan23_q2 f seed (by change 5406714≤f.WF; omega) (by change f.WF≤5408761; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan24 499990000000000000 _ _ gapPlan24_q1 f seed (by change 5408762≤f.WF; omega) (by change f.WF≤5410225; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan24 999980000000000000 _ _ gapPlan24_q2 f seed (by change 5408762≤f.WF; omega) (by change f.WF≤5410225; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5422218 : f.WF ≤ 5422218
    ·
      by_cases h_5418323 : f.WF ≤ 5418323
      ·
        by_cases h_5415227 : f.WF ≤ 5415227
        ·
          by_cases h_5411689 : f.WF ≤ 5411689
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan25 499990000000000000 _ _ gapPlan25_q1 f seed (by change 5410226≤f.WF; omega) (by change f.WF≤5411689; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan25 999980000000000000 _ _ gapPlan25_q2 f seed (by change 5410226≤f.WF; omega) (by change f.WF≤5411689; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5413458 : f.WF ≤ 5413458
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan26 499990000000000000 _ _ gapPlan26_q1 f seed (by change 5411690≤f.WF; omega) (by change f.WF≤5413458; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan26 999980000000000000 _ _ gapPlan26_q2 f seed (by change 5411690≤f.WF; omega) (by change f.WF≤5413458; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan27 499990000000000000 _ _ gapPlan27_q1 f seed (by change 5413459≤f.WF; omega) (by change f.WF≤5415227; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan27 999980000000000000 _ _ gapPlan27_q2 f seed (by change 5413459≤f.WF; omega) (by change f.WF≤5415227; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5416775 : f.WF ≤ 5416775
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan28 499990000000000000 _ _ gapPlan28_q1 f seed (by change 5415228≤f.WF; omega) (by change f.WF≤5416775; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan28 999980000000000000 _ _ gapPlan28_q2 f seed (by change 5415228≤f.WF; omega) (by change f.WF≤5416775; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5417549 : f.WF ≤ 5417549
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan29 499990000000000000 _ _ gapPlan29_q1 f seed (by change 5416776≤f.WF; omega) (by change f.WF≤5417549; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan29 999980000000000000 _ _ gapPlan29_q2 f seed (by change 5416776≤f.WF; omega) (by change f.WF≤5417549; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan30 499990000000000000 _ _ gapPlan30_q1 f seed (by change 5417550≤f.WF; omega) (by change f.WF≤5418323; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan30 999980000000000000 _ _ gapPlan30_q2 f seed (by change 5417550≤f.WF; omega) (by change f.WF≤5418323; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5420355 : f.WF ≤ 5420355
        ·
          by_cases h_5419001 : f.WF ≤ 5419001
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan31 499990000000000000 _ _ gapPlan31_q1 f seed (by change 5418324≤f.WF; omega) (by change f.WF≤5419001; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan31 999980000000000000 _ _ gapPlan31_q2 f seed (by change 5418324≤f.WF; omega) (by change f.WF≤5419001; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5419678 : f.WF ≤ 5419678
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan32 499990000000000000 _ _ gapPlan32_q1 f seed (by change 5419002≤f.WF; omega) (by change f.WF≤5419678; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan32 999980000000000000 _ _ gapPlan32_q2 f seed (by change 5419002≤f.WF; omega) (by change f.WF≤5419678; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan33 499990000000000000 _ _ gapPlan33_q1 f seed (by change 5419679≤f.WF; omega) (by change f.WF≤5420355; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan33 999980000000000000 _ _ gapPlan33_q2 f seed (by change 5419679≤f.WF; omega) (by change f.WF≤5420355; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5421032 : f.WF ≤ 5421032
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan34 499990000000000000 _ _ gapPlan34_q1 f seed (by change 5420356≤f.WF; omega) (by change f.WF≤5421032; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan34 999980000000000000 _ _ gapPlan34_q2 f seed (by change 5420356≤f.WF; omega) (by change f.WF≤5421032; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5421625 : f.WF ≤ 5421625
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan35 499990000000000000 _ _ gapPlan35_q1 f seed (by change 5421033≤f.WF; omega) (by change f.WF≤5421625; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan35 999980000000000000 _ _ gapPlan35_q2 f seed (by change 5421033≤f.WF; omega) (by change f.WF≤5421625; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan36 499990000000000000 _ _ gapPlan36_q1 f seed (by change 5421626≤f.WF; omega) (by change f.WF≤5422218; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan36 999980000000000000 _ _ gapPlan36_q2 f seed (by change 5421626≤f.WF; omega) (by change f.WF≤5422218; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5425218 : f.WF ≤ 5425218
      ·
        by_cases h_5423922 : f.WF ≤ 5423922
        ·
          by_cases h_5422811 : f.WF ≤ 5422811
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan37 499990000000000000 _ _ gapPlan37_q1 f seed (by change 5422219≤f.WF; omega) (by change f.WF≤5422811; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan37 999980000000000000 _ _ gapPlan37_q2 f seed (by change 5422219≤f.WF; omega) (by change f.WF≤5422811; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5423403 : f.WF ≤ 5423403
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan38 499990000000000000 _ _ gapPlan38_q1 f seed (by change 5422812≤f.WF; omega) (by change f.WF≤5423403; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan38 999980000000000000 _ _ gapPlan38_q2 f seed (by change 5422812≤f.WF; omega) (by change f.WF≤5423403; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan39 499990000000000000 _ _ gapPlan39_q1 f seed (by change 5423404≤f.WF; omega) (by change f.WF≤5423922; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan39 999980000000000000 _ _ gapPlan39_q2 f seed (by change 5423404≤f.WF; omega) (by change f.WF≤5423922; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5424440 : f.WF ≤ 5424440
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan40 499990000000000000 _ _ gapPlan40_q1 f seed (by change 5423923≤f.WF; omega) (by change f.WF≤5424440; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan40 999980000000000000 _ _ gapPlan40_q2 f seed (by change 5423923≤f.WF; omega) (by change f.WF≤5424440; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5424959 : f.WF ≤ 5424959
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan41 499990000000000000 _ _ gapPlan41_q1 f seed (by change 5424441≤f.WF; omega) (by change f.WF≤5424959; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan41 999980000000000000 _ _ gapPlan41_q2 f seed (by change 5424441≤f.WF; omega) (by change f.WF≤5424959; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan42 499990000000000000 _ _ gapPlan42_q1 f seed (by change 5424960≤f.WF; omega) (by change f.WF≤5425218; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan42 999980000000000000 _ _ gapPlan42_q2 f seed (by change 5424960≤f.WF; omega) (by change f.WF≤5425218; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5426239 : f.WF ≤ 5426239
        ·
          by_cases h_5425477 : f.WF ≤ 5425477
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan43 499990000000000000 _ _ gapPlan43_q1 f seed (by change 5425219≤f.WF; omega) (by change f.WF≤5425477; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan43 999980000000000000 _ _ gapPlan43_q2 f seed (by change 5425219≤f.WF; omega) (by change f.WF≤5425477; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5425858 : f.WF ≤ 5425858
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan44 499990000000000000 _ _ gapPlan44_q1 f seed (by change 5425478≤f.WF; omega) (by change f.WF≤5425858; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan44 999980000000000000 _ _ gapPlan44_q2 f seed (by change 5425478≤f.WF; omega) (by change f.WF≤5425858; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan45 499990000000000000 _ _ gapPlan45_q1 f seed (by change 5425859≤f.WF; omega) (by change f.WF≤5426239; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan45 999980000000000000 _ _ gapPlan45_q2 f seed (by change 5425859≤f.WF; omega) (by change f.WF≤5426239; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5426620 : f.WF ≤ 5426620
          ·
            by_cases h_5426430 : f.WF ≤ 5426430
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan46 499990000000000000 _ _ gapPlan46_q1 f seed (by change 5426240≤f.WF; omega) (by change f.WF≤5426430; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan46 999980000000000000 _ _ gapPlan46_q2 f seed (by change 5426240≤f.WF; omega) (by change f.WF≤5426430; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan47 499990000000000000 _ _ gapPlan47_q1 f seed (by change 5426431≤f.WF; omega) (by change f.WF≤5426620; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan47 999980000000000000 _ _ gapPlan47_q2 f seed (by change 5426431≤f.WF; omega) (by change f.WF≤5426620; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5426810 : f.WF ≤ 5426810
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan48 499990000000000000 _ _ gapPlan48_q1 f seed (by change 5426621≤f.WF; omega) (by change f.WF≤5426810; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan48 999980000000000000 _ _ gapPlan48_q2 f seed (by change 5426621≤f.WF; omega) (by change f.WF≤5426810; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan49 499990000000000000 _ _ gapPlan49_q1 f seed (by change 5426811≤f.WF; omega) (by change f.WF≤5427000; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan49 999980000000000000 _ _ gapPlan49_q2 f seed (by change 5426811≤f.WF; omega) (by change f.WF≤5427000; omega) ncap S P Az deg onF many agree bad forced gap

theorem band1OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5427000)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 19846)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481707 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases h_5410225 : f.WF ≤ 5410225
  ·
    by_cases h_5369849 : f.WF ≤ 5369849
    ·
      by_cases h_5328889 : f.WF ≤ 5328889
      ·
        by_cases h_5292025 : f.WF ≤ 5292025
        ·
          by_cases h_5259257 : f.WF ≤ 5259257
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan0 _ _ gapPlan0_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S Az deg onF many agree forced gap).trans gapPlan0_deg
          ·
            by_cases h_5275641 : f.WF ≤ 5275641
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan1 _ _ gapPlan1_q1 (by decide) f lift seed (by change 5259258≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S Az deg onF many agree forced gap).trans gapPlan1_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan2 _ _ gapPlan2_q1 (by decide) f lift seed (by change 5275642≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S Az deg onF many agree forced gap).trans gapPlan2_deg
        ·
          by_cases h_5304313 : f.WF ≤ 5304313
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan3 _ _ gapPlan3_q1 (by decide) f lift seed (by change 5292026≤f.WF; omega) (by change f.WF≤5304313; omega) ncap S Az deg onF many agree forced gap).trans gapPlan3_deg
          ·
            by_cases h_5316601 : f.WF ≤ 5316601
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan4 _ _ gapPlan4_q1 (by decide) f lift seed (by change 5304314≤f.WF; omega) (by change f.WF≤5316601; omega) ncap S Az deg onF many agree forced gap).trans gapPlan4_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan5 _ _ gapPlan5_q1 (by decide) f lift seed (by change 5316602≤f.WF; omega) (by change f.WF≤5328889; omega) ncap S Az deg onF many agree forced gap).trans gapPlan5_deg
      ·
        by_cases h_5353465 : f.WF ≤ 5353465
        ·
          by_cases h_5337081 : f.WF ≤ 5337081
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan6 _ _ gapPlan6_q1 (by decide) f lift seed (by change 5328890≤f.WF; omega) (by change f.WF≤5337081; omega) ncap S Az deg onF many agree forced gap).trans gapPlan6_deg
          ·
            by_cases h_5345273 : f.WF ≤ 5345273
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan7 _ _ gapPlan7_q1 (by decide) f lift seed (by change 5337082≤f.WF; omega) (by change f.WF≤5345273; omega) ncap S Az deg onF many agree forced gap).trans gapPlan7_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan8 _ _ gapPlan8_q1 (by decide) f lift seed (by change 5345274≤f.WF; omega) (by change f.WF≤5353465; omega) ncap S Az deg onF many agree forced gap).trans gapPlan8_deg
        ·
          by_cases h_5361657 : f.WF ≤ 5361657
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan9 _ _ gapPlan9_q1 (by decide) f lift seed (by change 5353466≤f.WF; omega) (by change f.WF≤5361657; omega) ncap S Az deg onF many agree forced gap).trans gapPlan9_deg
          ·
            by_cases h_5365753 : f.WF ≤ 5365753
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan10 _ _ gapPlan10_q1 (by decide) f lift seed (by change 5361658≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S Az deg onF many agree forced gap).trans gapPlan10_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan11 _ _ gapPlan11_q1 (by decide) f lift seed (by change 5365754≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S Az deg onF many agree forced gap).trans gapPlan11_deg
    ·
      by_cases h_5396473 : f.WF ≤ 5396473
      ·
        by_cases h_5385209 : f.WF ≤ 5385209
        ·
          by_cases h_5375993 : f.WF ≤ 5375993
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan12 _ _ gapPlan12_q1 (by decide) f lift seed (by change 5369850≤f.WF; omega) (by change f.WF≤5375993; omega) ncap S Az deg onF many agree forced gap).trans gapPlan12_deg
          ·
            by_cases h_5382137 : f.WF ≤ 5382137
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan13 _ _ gapPlan13_q1 (by decide) f lift seed (by change 5375994≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S Az deg onF many agree forced gap).trans gapPlan13_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan14 _ _ gapPlan14_q1 (by decide) f lift seed (by change 5382138≤f.WF; omega) (by change f.WF≤5385209; omega) ncap S Az deg onF many agree forced gap).trans gapPlan14_deg
        ·
          by_cases h_5388281 : f.WF ≤ 5388281
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan15 _ _ gapPlan15_q1 (by decide) f lift seed (by change 5385210≤f.WF; omega) (by change f.WF≤5388281; omega) ncap S Az deg onF many agree forced gap).trans gapPlan15_deg
          ·
            by_cases h_5392377 : f.WF ≤ 5392377
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan16 _ _ gapPlan16_q1 (by decide) f lift seed (by change 5388282≤f.WF; omega) (by change f.WF≤5392377; omega) ncap S Az deg onF many agree forced gap).trans gapPlan16_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan17 _ _ gapPlan17_q1 (by decide) f lift seed (by change 5392378≤f.WF; omega) (by change f.WF≤5396473; omega) ncap S Az deg onF many agree forced gap).trans gapPlan17_deg
      ·
        by_cases h_5402617 : f.WF ≤ 5402617
        ·
          by_cases h_5398521 : f.WF ≤ 5398521
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan18 _ _ gapPlan18_q1 (by decide) f lift seed (by change 5396474≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S Az deg onF many agree forced gap).trans gapPlan18_deg
          ·
            by_cases h_5400569 : f.WF ≤ 5400569
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan19 _ _ gapPlan19_q1 (by decide) f lift seed (by change 5398522≤f.WF; omega) (by change f.WF≤5400569; omega) ncap S Az deg onF many agree forced gap).trans gapPlan19_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan20 _ _ gapPlan20_q1 (by decide) f lift seed (by change 5400570≤f.WF; omega) (by change f.WF≤5402617; omega) ncap S Az deg onF many agree forced gap).trans gapPlan20_deg
        ·
          by_cases h_5406713 : f.WF ≤ 5406713
          ·
            by_cases h_5404665 : f.WF ≤ 5404665
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan21 _ _ gapPlan21_q1 (by decide) f lift seed (by change 5402618≤f.WF; omega) (by change f.WF≤5404665; omega) ncap S Az deg onF many agree forced gap).trans gapPlan21_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan22 _ _ gapPlan22_q1 (by decide) f lift seed (by change 5404666≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S Az deg onF many agree forced gap).trans gapPlan22_deg
          ·
            by_cases h_5408761 : f.WF ≤ 5408761
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan23 _ _ gapPlan23_q1 (by decide) f lift seed (by change 5406714≤f.WF; omega) (by change f.WF≤5408761; omega) ncap S Az deg onF many agree forced gap).trans gapPlan23_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan24 _ _ gapPlan24_q1 (by decide) f lift seed (by change 5408762≤f.WF; omega) (by change f.WF≤5410225; omega) ncap S Az deg onF many agree forced gap).trans gapPlan24_deg
  ·
    by_cases h_5422218 : f.WF ≤ 5422218
    ·
      by_cases h_5418323 : f.WF ≤ 5418323
      ·
        by_cases h_5415227 : f.WF ≤ 5415227
        ·
          by_cases h_5411689 : f.WF ≤ 5411689
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan25 _ _ gapPlan25_q1 (by decide) f lift seed (by change 5410226≤f.WF; omega) (by change f.WF≤5411689; omega) ncap S Az deg onF many agree forced gap).trans gapPlan25_deg
          ·
            by_cases h_5413458 : f.WF ≤ 5413458
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan26 _ _ gapPlan26_q1 (by decide) f lift seed (by change 5411690≤f.WF; omega) (by change f.WF≤5413458; omega) ncap S Az deg onF many agree forced gap).trans gapPlan26_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan27 _ _ gapPlan27_q1 (by decide) f lift seed (by change 5413459≤f.WF; omega) (by change f.WF≤5415227; omega) ncap S Az deg onF many agree forced gap).trans gapPlan27_deg
        ·
          by_cases h_5416775 : f.WF ≤ 5416775
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan28 _ _ gapPlan28_q1 (by decide) f lift seed (by change 5415228≤f.WF; omega) (by change f.WF≤5416775; omega) ncap S Az deg onF many agree forced gap).trans gapPlan28_deg
          ·
            by_cases h_5417549 : f.WF ≤ 5417549
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan29 _ _ gapPlan29_q1 (by decide) f lift seed (by change 5416776≤f.WF; omega) (by change f.WF≤5417549; omega) ncap S Az deg onF many agree forced gap).trans gapPlan29_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan30 _ _ gapPlan30_q1 (by decide) f lift seed (by change 5417550≤f.WF; omega) (by change f.WF≤5418323; omega) ncap S Az deg onF many agree forced gap).trans gapPlan30_deg
      ·
        by_cases h_5420355 : f.WF ≤ 5420355
        ·
          by_cases h_5419001 : f.WF ≤ 5419001
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan31 _ _ gapPlan31_q1 (by decide) f lift seed (by change 5418324≤f.WF; omega) (by change f.WF≤5419001; omega) ncap S Az deg onF many agree forced gap).trans gapPlan31_deg
          ·
            by_cases h_5419678 : f.WF ≤ 5419678
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan32 _ _ gapPlan32_q1 (by decide) f lift seed (by change 5419002≤f.WF; omega) (by change f.WF≤5419678; omega) ncap S Az deg onF many agree forced gap).trans gapPlan32_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan33 _ _ gapPlan33_q1 (by decide) f lift seed (by change 5419679≤f.WF; omega) (by change f.WF≤5420355; omega) ncap S Az deg onF many agree forced gap).trans gapPlan33_deg
        ·
          by_cases h_5421032 : f.WF ≤ 5421032
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan34 _ _ gapPlan34_q1 (by decide) f lift seed (by change 5420356≤f.WF; omega) (by change f.WF≤5421032; omega) ncap S Az deg onF many agree forced gap).trans gapPlan34_deg
          ·
            by_cases h_5421625 : f.WF ≤ 5421625
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan35 _ _ gapPlan35_q1 (by decide) f lift seed (by change 5421033≤f.WF; omega) (by change f.WF≤5421625; omega) ncap S Az deg onF many agree forced gap).trans gapPlan35_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan36 _ _ gapPlan36_q1 (by decide) f lift seed (by change 5421626≤f.WF; omega) (by change f.WF≤5422218; omega) ncap S Az deg onF many agree forced gap).trans gapPlan36_deg
    ·
      by_cases h_5425218 : f.WF ≤ 5425218
      ·
        by_cases h_5423922 : f.WF ≤ 5423922
        ·
          by_cases h_5422811 : f.WF ≤ 5422811
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan37 _ _ gapPlan37_q1 (by decide) f lift seed (by change 5422219≤f.WF; omega) (by change f.WF≤5422811; omega) ncap S Az deg onF many agree forced gap).trans gapPlan37_deg
          ·
            by_cases h_5423403 : f.WF ≤ 5423403
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan38 _ _ gapPlan38_q1 (by decide) f lift seed (by change 5422812≤f.WF; omega) (by change f.WF≤5423403; omega) ncap S Az deg onF many agree forced gap).trans gapPlan38_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan39 _ _ gapPlan39_q1 (by decide) f lift seed (by change 5423404≤f.WF; omega) (by change f.WF≤5423922; omega) ncap S Az deg onF many agree forced gap).trans gapPlan39_deg
        ·
          by_cases h_5424440 : f.WF ≤ 5424440
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan40 _ _ gapPlan40_q1 (by decide) f lift seed (by change 5423923≤f.WF; omega) (by change f.WF≤5424440; omega) ncap S Az deg onF many agree forced gap).trans gapPlan40_deg
          ·
            by_cases h_5424959 : f.WF ≤ 5424959
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan41 _ _ gapPlan41_q1 (by decide) f lift seed (by change 5424441≤f.WF; omega) (by change f.WF≤5424959; omega) ncap S Az deg onF many agree forced gap).trans gapPlan41_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan42 _ _ gapPlan42_q1 (by decide) f lift seed (by change 5424960≤f.WF; omega) (by change f.WF≤5425218; omega) ncap S Az deg onF many agree forced gap).trans gapPlan42_deg
      ·
        by_cases h_5426239 : f.WF ≤ 5426239
        ·
          by_cases h_5425477 : f.WF ≤ 5425477
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan43 _ _ gapPlan43_q1 (by decide) f lift seed (by change 5425219≤f.WF; omega) (by change f.WF≤5425477; omega) ncap S Az deg onF many agree forced gap).trans gapPlan43_deg
          ·
            by_cases h_5425858 : f.WF ≤ 5425858
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan44 _ _ gapPlan44_q1 (by decide) f lift seed (by change 5425478≤f.WF; omega) (by change f.WF≤5425858; omega) ncap S Az deg onF many agree forced gap).trans gapPlan44_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan45 _ _ gapPlan45_q1 (by decide) f lift seed (by change 5425859≤f.WF; omega) (by change f.WF≤5426239; omega) ncap S Az deg onF many agree forced gap).trans gapPlan45_deg
        ·
          by_cases h_5426620 : f.WF ≤ 5426620
          ·
            by_cases h_5426430 : f.WF ≤ 5426430
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan46 _ _ gapPlan46_q1 (by decide) f lift seed (by change 5426240≤f.WF; omega) (by change f.WF≤5426430; omega) ncap S Az deg onF many agree forced gap).trans gapPlan46_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan47 _ _ gapPlan47_q1 (by decide) f lift seed (by change 5426431≤f.WF; omega) (by change f.WF≤5426620; omega) ncap S Az deg onF many agree forced gap).trans gapPlan47_deg
          ·
            by_cases h_5426810 : f.WF ≤ 5426810
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan48 _ _ gapPlan48_q1 (by decide) f lift seed (by change 5426621≤f.WF; omega) (by change f.WF≤5426810; omega) ncap S Az deg onF many agree forced gap).trans gapPlan48_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan49 _ _ gapPlan49_q1 (by decide) f lift seed (by change 5426811≤f.WF; omega) (by change f.WF≤5427000; omega) ncap S Az deg onF many agree forced gap).trans gapPlan49_deg

theorem band2OriginalLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5872020)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤19846)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481707≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,32000≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤199999000000000000*q := by
  by_cases h_5515001 : f.WF ≤ 5515001
  ·
    by_cases h_5470201 : f.WF ≤ 5470201
    ·
      by_cases h_5398521 : f.WF ≤ 5398521
      ·
        by_cases h_5324793 : f.WF ≤ 5324793
        ·
          by_cases h_5275641 : f.WF ≤ 5275641
          ·
            by_cases h_5259257 : f.WF ≤ 5259257
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan50 199999000000000000 _ _ gapPlan50_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan50 399998000000000000 _ _ gapPlan50_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan51 199999000000000000 _ _ gapPlan51_q1 f seed (by change 5259258≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan51 399998000000000000 _ _ gapPlan51_q2 f seed (by change 5259258≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5292025 : f.WF ≤ 5292025
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan52 199999000000000000 _ _ gapPlan52_q1 f seed (by change 5275642≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan52 399998000000000000 _ _ gapPlan52_q2 f seed (by change 5275642≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5308409 : f.WF ≤ 5308409
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan53 199999000000000000 _ _ gapPlan53_q1 f seed (by change 5292026≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan53 399998000000000000 _ _ gapPlan53_q2 f seed (by change 5292026≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan54 199999000000000000 _ _ gapPlan54_q1 f seed (by change 5308410≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan54 399998000000000000 _ _ gapPlan54_q2 f seed (by change 5308410≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5365753 : f.WF ≤ 5365753
          ·
            by_cases h_5341177 : f.WF ≤ 5341177
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan55 199999000000000000 _ _ gapPlan55_q1 f seed (by change 5324794≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan55 399998000000000000 _ _ gapPlan55_q2 f seed (by change 5324794≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5353465 : f.WF ≤ 5353465
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan56 199999000000000000 _ _ gapPlan56_q1 f seed (by change 5341178≤f.WF; omega) (by change f.WF≤5353465; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan56 399998000000000000 _ _ gapPlan56_q2 f seed (by change 5341178≤f.WF; omega) (by change f.WF≤5353465; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan57 199999000000000000 _ _ gapPlan57_q1 f seed (by change 5353466≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan57 399998000000000000 _ _ gapPlan57_q2 f seed (by change 5353466≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5378041 : f.WF ≤ 5378041
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan58 199999000000000000 _ _ gapPlan58_q1 f seed (by change 5365754≤f.WF; omega) (by change f.WF≤5378041; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan58 399998000000000000 _ _ gapPlan58_q2 f seed (by change 5365754≤f.WF; omega) (by change f.WF≤5378041; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5390329 : f.WF ≤ 5390329
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan59 199999000000000000 _ _ gapPlan59_q1 f seed (by change 5378042≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan59 399998000000000000 _ _ gapPlan59_q2 f seed (by change 5378042≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan60 199999000000000000 _ _ gapPlan60_q1 f seed (by change 5390330≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan60 399998000000000000 _ _ gapPlan60_q2 f seed (by change 5390330≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5439481 : f.WF ≤ 5439481
        ·
          by_cases h_5414905 : f.WF ≤ 5414905
          ·
            by_cases h_5406713 : f.WF ≤ 5406713
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan61 199999000000000000 _ _ gapPlan61_q1 f seed (by change 5398522≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan61 399998000000000000 _ _ gapPlan61_q2 f seed (by change 5398522≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan62 199999000000000000 _ _ gapPlan62_q1 f seed (by change 5406714≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan62 399998000000000000 _ _ gapPlan62_q2 f seed (by change 5406714≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5423097 : f.WF ≤ 5423097
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan63 199999000000000000 _ _ gapPlan63_q1 f seed (by change 5414906≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan63 399998000000000000 _ _ gapPlan63_q2 f seed (by change 5414906≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5431289 : f.WF ≤ 5431289
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan64 199999000000000000 _ _ gapPlan64_q1 f seed (by change 5423098≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan64 399998000000000000 _ _ gapPlan64_q2 f seed (by change 5423098≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan65 199999000000000000 _ _ gapPlan65_q1 f seed (by change 5431290≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan65 399998000000000000 _ _ gapPlan65_q2 f seed (by change 5431290≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5457913 : f.WF ≤ 5457913
          ·
            by_cases h_5445625 : f.WF ≤ 5445625
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan66 199999000000000000 _ _ gapPlan66_q1 f seed (by change 5439482≤f.WF; omega) (by change f.WF≤5445625; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan66 399998000000000000 _ _ gapPlan66_q2 f seed (by change 5439482≤f.WF; omega) (by change f.WF≤5445625; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5451769 : f.WF ≤ 5451769
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan67 199999000000000000 _ _ gapPlan67_q1 f seed (by change 5445626≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan67 399998000000000000 _ _ gapPlan67_q2 f seed (by change 5445626≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan68 199999000000000000 _ _ gapPlan68_q1 f seed (by change 5451770≤f.WF; omega) (by change f.WF≤5457913; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan68 399998000000000000 _ _ gapPlan68_q2 f seed (by change 5451770≤f.WF; omega) (by change f.WF≤5457913; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5462009 : f.WF ≤ 5462009
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan69 199999000000000000 _ _ gapPlan69_q1 f seed (by change 5457914≤f.WF; omega) (by change f.WF≤5462009; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan69 399998000000000000 _ _ gapPlan69_q2 f seed (by change 5457914≤f.WF; omega) (by change f.WF≤5462009; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5466105 : f.WF ≤ 5466105
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan70 199999000000000000 _ _ gapPlan70_q1 f seed (by change 5462010≤f.WF; omega) (by change f.WF≤5466105; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan70 399998000000000000 _ _ gapPlan70_q2 f seed (by change 5462010≤f.WF; omega) (by change f.WF≤5466105; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan71 199999000000000000 _ _ gapPlan71_q1 f seed (by change 5466106≤f.WF; omega) (by change f.WF≤5470201; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan71 399998000000000000 _ _ gapPlan71_q2 f seed (by change 5466106≤f.WF; omega) (by change f.WF≤5470201; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5500921 : f.WF ≤ 5500921
      ·
        by_cases h_5487609 : f.WF ≤ 5487609
        ·
          by_cases h_5478393 : f.WF ≤ 5478393
          ·
            by_cases h_5474297 : f.WF ≤ 5474297
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan72 199999000000000000 _ _ gapPlan72_q1 f seed (by change 5470202≤f.WF; omega) (by change f.WF≤5474297; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan72 399998000000000000 _ _ gapPlan72_q2 f seed (by change 5470202≤f.WF; omega) (by change f.WF≤5474297; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan73 199999000000000000 _ _ gapPlan73_q1 f seed (by change 5474298≤f.WF; omega) (by change f.WF≤5478393; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan73 399998000000000000 _ _ gapPlan73_q2 f seed (by change 5474298≤f.WF; omega) (by change f.WF≤5478393; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5481465 : f.WF ≤ 5481465
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan74 199999000000000000 _ _ gapPlan74_q1 f seed (by change 5478394≤f.WF; omega) (by change f.WF≤5481465; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan74 399998000000000000 _ _ gapPlan74_q2 f seed (by change 5478394≤f.WF; omega) (by change f.WF≤5481465; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5484537 : f.WF ≤ 5484537
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan75 199999000000000000 _ _ gapPlan75_q1 f seed (by change 5481466≤f.WF; omega) (by change f.WF≤5484537; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan75 399998000000000000 _ _ gapPlan75_q2 f seed (by change 5481466≤f.WF; omega) (by change f.WF≤5484537; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan76 199999000000000000 _ _ gapPlan76_q1 f seed (by change 5484538≤f.WF; omega) (by change f.WF≤5487609; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan76 399998000000000000 _ _ gapPlan76_q2 f seed (by change 5484538≤f.WF; omega) (by change f.WF≤5487609; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5494777 : f.WF ≤ 5494777
          ·
            by_cases h_5490681 : f.WF ≤ 5490681
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan77 199999000000000000 _ _ gapPlan77_q1 f seed (by change 5487610≤f.WF; omega) (by change f.WF≤5490681; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan77 399998000000000000 _ _ gapPlan77_q2 f seed (by change 5487610≤f.WF; omega) (by change f.WF≤5490681; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5492729 : f.WF ≤ 5492729
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan78 199999000000000000 _ _ gapPlan78_q1 f seed (by change 5490682≤f.WF; omega) (by change f.WF≤5492729; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan78 399998000000000000 _ _ gapPlan78_q2 f seed (by change 5490682≤f.WF; omega) (by change f.WF≤5492729; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan79 199999000000000000 _ _ gapPlan79_q1 f seed (by change 5492730≤f.WF; omega) (by change f.WF≤5494777; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan79 399998000000000000 _ _ gapPlan79_q2 f seed (by change 5492730≤f.WF; omega) (by change f.WF≤5494777; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5496825 : f.WF ≤ 5496825
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan80 199999000000000000 _ _ gapPlan80_q1 f seed (by change 5494778≤f.WF; omega) (by change f.WF≤5496825; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan80 399998000000000000 _ _ gapPlan80_q2 f seed (by change 5494778≤f.WF; omega) (by change f.WF≤5496825; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5498873 : f.WF ≤ 5498873
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan81 199999000000000000 _ _ gapPlan81_q1 f seed (by change 5496826≤f.WF; omega) (by change f.WF≤5498873; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan81 399998000000000000 _ _ gapPlan81_q2 f seed (by change 5496826≤f.WF; omega) (by change f.WF≤5498873; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan82 199999000000000000 _ _ gapPlan82_q1 f seed (by change 5498874≤f.WF; omega) (by change f.WF≤5500921; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan82 399998000000000000 _ _ gapPlan82_q2 f seed (by change 5498874≤f.WF; omega) (by change f.WF≤5500921; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5509113 : f.WF ≤ 5509113
        ·
          by_cases h_5504505 : f.WF ≤ 5504505
          ·
            by_cases h_5502969 : f.WF ≤ 5502969
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan83 199999000000000000 _ _ gapPlan83_q1 f seed (by change 5500922≤f.WF; omega) (by change f.WF≤5502969; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan83 399998000000000000 _ _ gapPlan83_q2 f seed (by change 5500922≤f.WF; omega) (by change f.WF≤5502969; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan84 199999000000000000 _ _ gapPlan84_q1 f seed (by change 5502970≤f.WF; omega) (by change f.WF≤5504505; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan84 399998000000000000 _ _ gapPlan84_q2 f seed (by change 5502970≤f.WF; omega) (by change f.WF≤5504505; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5506041 : f.WF ≤ 5506041
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan85 199999000000000000 _ _ gapPlan85_q1 f seed (by change 5504506≤f.WF; omega) (by change f.WF≤5506041; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan85 399998000000000000 _ _ gapPlan85_q2 f seed (by change 5504506≤f.WF; omega) (by change f.WF≤5506041; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5507577 : f.WF ≤ 5507577
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan86 199999000000000000 _ _ gapPlan86_q1 f seed (by change 5506042≤f.WF; omega) (by change f.WF≤5507577; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan86 399998000000000000 _ _ gapPlan86_q2 f seed (by change 5506042≤f.WF; omega) (by change f.WF≤5507577; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan87 199999000000000000 _ _ gapPlan87_q1 f seed (by change 5507578≤f.WF; omega) (by change f.WF≤5509113; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan87 399998000000000000 _ _ gapPlan87_q2 f seed (by change 5507578≤f.WF; omega) (by change f.WF≤5509113; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5512185 : f.WF ≤ 5512185
          ·
            by_cases h_5510137 : f.WF ≤ 5510137
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan88 199999000000000000 _ _ gapPlan88_q1 f seed (by change 5509114≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan88 399998000000000000 _ _ gapPlan88_q2 f seed (by change 5509114≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5511161 : f.WF ≤ 5511161
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan89 199999000000000000 _ _ gapPlan89_q1 f seed (by change 5510138≤f.WF; omega) (by change f.WF≤5511161; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan89 399998000000000000 _ _ gapPlan89_q2 f seed (by change 5510138≤f.WF; omega) (by change f.WF≤5511161; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan90 199999000000000000 _ _ gapPlan90_q1 f seed (by change 5511162≤f.WF; omega) (by change f.WF≤5512185; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan90 399998000000000000 _ _ gapPlan90_q2 f seed (by change 5511162≤f.WF; omega) (by change f.WF≤5512185; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5513209 : f.WF ≤ 5513209
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan91 199999000000000000 _ _ gapPlan91_q1 f seed (by change 5512186≤f.WF; omega) (by change f.WF≤5513209; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan91 399998000000000000 _ _ gapPlan91_q2 f seed (by change 5512186≤f.WF; omega) (by change f.WF≤5513209; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5514233 : f.WF ≤ 5514233
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan92 199999000000000000 _ _ gapPlan92_q1 f seed (by change 5513210≤f.WF; omega) (by change f.WF≤5514233; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan92 399998000000000000 _ _ gapPlan92_q2 f seed (by change 5513210≤f.WF; omega) (by change f.WF≤5514233; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan93 199999000000000000 _ _ gapPlan93_q1 f seed (by change 5514234≤f.WF; omega) (by change f.WF≤5515001; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan93 399998000000000000 _ _ gapPlan93_q2 f seed (by change 5514234≤f.WF; omega) (by change f.WF≤5515001; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5523961 : f.WF ≤ 5523961
    ·
      by_cases h_5521145 : f.WF ≤ 5521145
      ·
        by_cases h_5518329 : f.WF ≤ 5518329
        ·
          by_cases h_5516537 : f.WF ≤ 5516537
          ·
            by_cases h_5515769 : f.WF ≤ 5515769
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan94 199999000000000000 _ _ gapPlan94_q1 f seed (by change 5515002≤f.WF; omega) (by change f.WF≤5515769; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan94 399998000000000000 _ _ gapPlan94_q2 f seed (by change 5515002≤f.WF; omega) (by change f.WF≤5515769; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan95 199999000000000000 _ _ gapPlan95_q1 f seed (by change 5515770≤f.WF; omega) (by change f.WF≤5516537; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan95 399998000000000000 _ _ gapPlan95_q2 f seed (by change 5515770≤f.WF; omega) (by change f.WF≤5516537; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5517305 : f.WF ≤ 5517305
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan96 199999000000000000 _ _ gapPlan96_q1 f seed (by change 5516538≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan96 399998000000000000 _ _ gapPlan96_q2 f seed (by change 5516538≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5517817 : f.WF ≤ 5517817
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan97 199999000000000000 _ _ gapPlan97_q1 f seed (by change 5517306≤f.WF; omega) (by change f.WF≤5517817; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan97 399998000000000000 _ _ gapPlan97_q2 f seed (by change 5517306≤f.WF; omega) (by change f.WF≤5517817; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan98 199999000000000000 _ _ gapPlan98_q1 f seed (by change 5517818≤f.WF; omega) (by change f.WF≤5518329; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan98 399998000000000000 _ _ gapPlan98_q2 f seed (by change 5517818≤f.WF; omega) (by change f.WF≤5518329; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5519865 : f.WF ≤ 5519865
          ·
            by_cases h_5518841 : f.WF ≤ 5518841
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan99 199999000000000000 _ _ gapPlan99_q1 f seed (by change 5518330≤f.WF; omega) (by change f.WF≤5518841; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan99 399998000000000000 _ _ gapPlan99_q2 f seed (by change 5518330≤f.WF; omega) (by change f.WF≤5518841; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5519353 : f.WF ≤ 5519353
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan100 199999000000000000 _ _ gapPlan100_q1 f seed (by change 5518842≤f.WF; omega) (by change f.WF≤5519353; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan100 399998000000000000 _ _ gapPlan100_q2 f seed (by change 5518842≤f.WF; omega) (by change f.WF≤5519353; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan101 199999000000000000 _ _ gapPlan101_q1 f seed (by change 5519354≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan101 399998000000000000 _ _ gapPlan101_q2 f seed (by change 5519354≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5520377 : f.WF ≤ 5520377
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan102 199999000000000000 _ _ gapPlan102_q1 f seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520377; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan102 399998000000000000 _ _ gapPlan102_q2 f seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520377; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5520761 : f.WF ≤ 5520761
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan103 199999000000000000 _ _ gapPlan103_q1 f seed (by change 5520378≤f.WF; omega) (by change f.WF≤5520761; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan103 399998000000000000 _ _ gapPlan103_q2 f seed (by change 5520378≤f.WF; omega) (by change f.WF≤5520761; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan104 199999000000000000 _ _ gapPlan104_q1 f seed (by change 5520762≤f.WF; omega) (by change f.WF≤5521145; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan104 399998000000000000 _ _ gapPlan104_q2 f seed (by change 5520762≤f.WF; omega) (by change f.WF≤5521145; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5522425 : f.WF ≤ 5522425
        ·
          by_cases h_5521657 : f.WF ≤ 5521657
          ·
            by_cases h_5521401 : f.WF ≤ 5521401
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan105 199999000000000000 _ _ gapPlan105_q1 f seed (by change 5521146≤f.WF; omega) (by change f.WF≤5521401; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan105 399998000000000000 _ _ gapPlan105_q2 f seed (by change 5521146≤f.WF; omega) (by change f.WF≤5521401; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan106 199999000000000000 _ _ gapPlan106_q1 f seed (by change 5521402≤f.WF; omega) (by change f.WF≤5521657; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan106 399998000000000000 _ _ gapPlan106_q2 f seed (by change 5521402≤f.WF; omega) (by change f.WF≤5521657; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5521913 : f.WF ≤ 5521913
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan107 199999000000000000 _ _ gapPlan107_q1 f seed (by change 5521658≤f.WF; omega) (by change f.WF≤5521913; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan107 399998000000000000 _ _ gapPlan107_q2 f seed (by change 5521658≤f.WF; omega) (by change f.WF≤5521913; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5522169 : f.WF ≤ 5522169
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan108 199999000000000000 _ _ gapPlan108_q1 f seed (by change 5521914≤f.WF; omega) (by change f.WF≤5522169; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan108 399998000000000000 _ _ gapPlan108_q2 f seed (by change 5521914≤f.WF; omega) (by change f.WF≤5522169; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan109 199999000000000000 _ _ gapPlan109_q1 f seed (by change 5522170≤f.WF; omega) (by change f.WF≤5522425; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan109 399998000000000000 _ _ gapPlan109_q2 f seed (by change 5522170≤f.WF; omega) (by change f.WF≤5522425; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5523065 : f.WF ≤ 5523065
          ·
            by_cases h_5522681 : f.WF ≤ 5522681
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan110 199999000000000000 _ _ gapPlan110_q1 f seed (by change 5522426≤f.WF; omega) (by change f.WF≤5522681; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan110 399998000000000000 _ _ gapPlan110_q2 f seed (by change 5522426≤f.WF; omega) (by change f.WF≤5522681; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5522873 : f.WF ≤ 5522873
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan111 199999000000000000 _ _ gapPlan111_q1 f seed (by change 5522682≤f.WF; omega) (by change f.WF≤5522873; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan111 399998000000000000 _ _ gapPlan111_q2 f seed (by change 5522682≤f.WF; omega) (by change f.WF≤5522873; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan112 199999000000000000 _ _ gapPlan112_q1 f seed (by change 5522874≤f.WF; omega) (by change f.WF≤5523065; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan112 399998000000000000 _ _ gapPlan112_q2 f seed (by change 5522874≤f.WF; omega) (by change f.WF≤5523065; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5523321 : f.WF ≤ 5523321
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan113 199999000000000000 _ _ gapPlan113_q1 f seed (by change 5523066≤f.WF; omega) (by change f.WF≤5523321; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan113 399998000000000000 _ _ gapPlan113_q2 f seed (by change 5523066≤f.WF; omega) (by change f.WF≤5523321; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5523577 : f.WF ≤ 5523577
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan114 199999000000000000 _ _ gapPlan114_q1 f seed (by change 5523322≤f.WF; omega) (by change f.WF≤5523577; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan114 399998000000000000 _ _ gapPlan114_q2 f seed (by change 5523322≤f.WF; omega) (by change f.WF≤5523577; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan115 199999000000000000 _ _ gapPlan115_q1 f seed (by change 5523578≤f.WF; omega) (by change f.WF≤5523961; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan115 399998000000000000 _ _ gapPlan115_q2 f seed (by change 5523578≤f.WF; omega) (by change f.WF≤5523961; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5537017 : f.WF ≤ 5537017
      ·
        by_cases h_5527033 : f.WF ≤ 5527033
        ·
          by_cases h_5525241 : f.WF ≤ 5525241
          ·
            by_cases h_5524473 : f.WF ≤ 5524473
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan116 199999000000000000 _ _ gapPlan116_q1 f seed (by change 5523962≤f.WF; omega) (by change f.WF≤5524473; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan116 399998000000000000 _ _ gapPlan116_q2 f seed (by change 5523962≤f.WF; omega) (by change f.WF≤5524473; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan117 199999000000000000 _ _ gapPlan117_q1 f seed (by change 5524474≤f.WF; omega) (by change f.WF≤5525241; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan117 399998000000000000 _ _ gapPlan117_q2 f seed (by change 5524474≤f.WF; omega) (by change f.WF≤5525241; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5525753 : f.WF ≤ 5525753
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan118 199999000000000000 _ _ gapPlan118_q1 f seed (by change 5525242≤f.WF; omega) (by change f.WF≤5525753; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan118 399998000000000000 _ _ gapPlan118_q2 f seed (by change 5525242≤f.WF; omega) (by change f.WF≤5525753; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5526265 : f.WF ≤ 5526265
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan119 199999000000000000 _ _ gapPlan119_q1 f seed (by change 5525754≤f.WF; omega) (by change f.WF≤5526265; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan119 399998000000000000 _ _ gapPlan119_q2 f seed (by change 5525754≤f.WF; omega) (by change f.WF≤5526265; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan120 199999000000000000 _ _ gapPlan120_q1 f seed (by change 5526266≤f.WF; omega) (by change f.WF≤5527033; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan120 399998000000000000 _ _ gapPlan120_q2 f seed (by change 5526266≤f.WF; omega) (by change f.WF≤5527033; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5529849 : f.WF ≤ 5529849
          ·
            by_cases h_5527801 : f.WF ≤ 5527801
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan121 199999000000000000 _ _ gapPlan121_q1 f seed (by change 5527034≤f.WF; omega) (by change f.WF≤5527801; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan121 399998000000000000 _ _ gapPlan121_q2 f seed (by change 5527034≤f.WF; omega) (by change f.WF≤5527801; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5528825 : f.WF ≤ 5528825
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan122 199999000000000000 _ _ gapPlan122_q1 f seed (by change 5527802≤f.WF; omega) (by change f.WF≤5528825; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan122 399998000000000000 _ _ gapPlan122_q2 f seed (by change 5527802≤f.WF; omega) (by change f.WF≤5528825; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan123 199999000000000000 _ _ gapPlan123_q1 f seed (by change 5528826≤f.WF; omega) (by change f.WF≤5529849; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan123 399998000000000000 _ _ gapPlan123_q2 f seed (by change 5528826≤f.WF; omega) (by change f.WF≤5529849; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5531385 : f.WF ≤ 5531385
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan124 199999000000000000 _ _ gapPlan124_q1 f seed (by change 5529850≤f.WF; omega) (by change f.WF≤5531385; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan124 399998000000000000 _ _ gapPlan124_q2 f seed (by change 5529850≤f.WF; omega) (by change f.WF≤5531385; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5532921 : f.WF ≤ 5532921
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan125 199999000000000000 _ _ gapPlan125_q1 f seed (by change 5531386≤f.WF; omega) (by change f.WF≤5532921; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan125 399998000000000000 _ _ gapPlan125_q2 f seed (by change 5531386≤f.WF; omega) (by change f.WF≤5532921; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan126 199999000000000000 _ _ gapPlan126_q1 f seed (by change 5532922≤f.WF; omega) (by change f.WF≤5537017; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan126 399998000000000000 _ _ gapPlan126_q2 f seed (by change 5532922≤f.WF; omega) (by change f.WF≤5537017; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5567737 : f.WF ≤ 5567737
        ·
          by_cases h_5543161 : f.WF ≤ 5543161
          ·
            by_cases h_5540089 : f.WF ≤ 5540089
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan127 199999000000000000 _ _ gapPlan127_q1 f seed (by change 5537018≤f.WF; omega) (by change f.WF≤5540089; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan127 399998000000000000 _ _ gapPlan127_q2 f seed (by change 5537018≤f.WF; omega) (by change f.WF≤5540089; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan128 199999000000000000 _ _ gapPlan128_q1 f seed (by change 5540090≤f.WF; omega) (by change f.WF≤5543161; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan128 399998000000000000 _ _ gapPlan128_q2 f seed (by change 5540090≤f.WF; omega) (by change f.WF≤5543161; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5551353 : f.WF ≤ 5551353
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan129 199999000000000000 _ _ gapPlan129_q1 f seed (by change 5543162≤f.WF; omega) (by change f.WF≤5551353; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan129 399998000000000000 _ _ gapPlan129_q2 f seed (by change 5543162≤f.WF; omega) (by change f.WF≤5551353; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5559545 : f.WF ≤ 5559545
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan130 199999000000000000 _ _ gapPlan130_q1 f seed (by change 5551354≤f.WF; omega) (by change f.WF≤5559545; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan130 399998000000000000 _ _ gapPlan130_q2 f seed (by change 5551354≤f.WF; omega) (by change f.WF≤5559545; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan131 199999000000000000 _ _ gapPlan131_q1 f seed (by change 5559546≤f.WF; omega) (by change f.WF≤5567737; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan131 399998000000000000 _ _ gapPlan131_q2 f seed (by change 5559546≤f.WF; omega) (by change f.WF≤5567737; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5682425 : f.WF ≤ 5682425
          ·
            by_cases h_5584121 : f.WF ≤ 5584121
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan132 199999000000000000 _ _ gapPlan132_q1 f seed (by change 5567738≤f.WF; omega) (by change f.WF≤5584121; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan132 399998000000000000 _ _ gapPlan132_q2 f seed (by change 5567738≤f.WF; omega) (by change f.WF≤5584121; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5616889 : f.WF ≤ 5616889
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan133 199999000000000000 _ _ gapPlan133_q1 f seed (by change 5584122≤f.WF; omega) (by change f.WF≤5616889; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan133 399998000000000000 _ _ gapPlan133_q2 f seed (by change 5584122≤f.WF; omega) (by change f.WF≤5616889; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan134 199999000000000000 _ _ gapPlan134_q1 f seed (by change 5616890≤f.WF; omega) (by change f.WF≤5682425; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan134 399998000000000000 _ _ gapPlan134_q2 f seed (by change 5616890≤f.WF; omega) (by change f.WF≤5682425; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5747961 : f.WF ≤ 5747961
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan135 199999000000000000 _ _ gapPlan135_q1 f seed (by change 5682426≤f.WF; omega) (by change f.WF≤5747961; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan135 399998000000000000 _ _ gapPlan135_q2 f seed (by change 5682426≤f.WF; omega) (by change f.WF≤5747961; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5813497 : f.WF ≤ 5813497
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan136 199999000000000000 _ _ gapPlan136_q1 f seed (by change 5747962≤f.WF; omega) (by change f.WF≤5813497; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan136 399998000000000000 _ _ gapPlan136_q2 f seed (by change 5747962≤f.WF; omega) (by change f.WF≤5813497; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan137 199999000000000000 _ _ gapPlan137_q1 f seed (by change 5813498≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan137 399998000000000000 _ _ gapPlan137_q2 f seed (by change 5813498≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap

theorem band2OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 19846)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481707 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 32000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases h_5515001 : f.WF ≤ 5515001
  ·
    by_cases h_5470201 : f.WF ≤ 5470201
    ·
      by_cases h_5398521 : f.WF ≤ 5398521
      ·
        by_cases h_5324793 : f.WF ≤ 5324793
        ·
          by_cases h_5275641 : f.WF ≤ 5275641
          ·
            by_cases h_5259257 : f.WF ≤ 5259257
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan50 _ _ gapPlan50_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S Az deg onF many agree forced gap).trans gapPlan50_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan51 _ _ gapPlan51_q1 (by decide) f lift seed (by change 5259258≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S Az deg onF many agree forced gap).trans gapPlan51_deg
          ·
            by_cases h_5292025 : f.WF ≤ 5292025
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan52 _ _ gapPlan52_q1 (by decide) f lift seed (by change 5275642≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S Az deg onF many agree forced gap).trans gapPlan52_deg
            ·
              by_cases h_5308409 : f.WF ≤ 5308409
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan53 _ _ gapPlan53_q1 (by decide) f lift seed (by change 5292026≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S Az deg onF many agree forced gap).trans gapPlan53_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan54 _ _ gapPlan54_q1 (by decide) f lift seed (by change 5308410≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S Az deg onF many agree forced gap).trans gapPlan54_deg
        ·
          by_cases h_5365753 : f.WF ≤ 5365753
          ·
            by_cases h_5341177 : f.WF ≤ 5341177
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan55 _ _ gapPlan55_q1 (by decide) f lift seed (by change 5324794≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S Az deg onF many agree forced gap).trans gapPlan55_deg
            ·
              by_cases h_5353465 : f.WF ≤ 5353465
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan56 _ _ gapPlan56_q1 (by decide) f lift seed (by change 5341178≤f.WF; omega) (by change f.WF≤5353465; omega) ncap S Az deg onF many agree forced gap).trans gapPlan56_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan57 _ _ gapPlan57_q1 (by decide) f lift seed (by change 5353466≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S Az deg onF many agree forced gap).trans gapPlan57_deg
          ·
            by_cases h_5378041 : f.WF ≤ 5378041
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan58 _ _ gapPlan58_q1 (by decide) f lift seed (by change 5365754≤f.WF; omega) (by change f.WF≤5378041; omega) ncap S Az deg onF many agree forced gap).trans gapPlan58_deg
            ·
              by_cases h_5390329 : f.WF ≤ 5390329
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan59 _ _ gapPlan59_q1 (by decide) f lift seed (by change 5378042≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S Az deg onF many agree forced gap).trans gapPlan59_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan60 _ _ gapPlan60_q1 (by decide) f lift seed (by change 5390330≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S Az deg onF many agree forced gap).trans gapPlan60_deg
      ·
        by_cases h_5439481 : f.WF ≤ 5439481
        ·
          by_cases h_5414905 : f.WF ≤ 5414905
          ·
            by_cases h_5406713 : f.WF ≤ 5406713
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan61 _ _ gapPlan61_q1 (by decide) f lift seed (by change 5398522≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S Az deg onF many agree forced gap).trans gapPlan61_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan62 _ _ gapPlan62_q1 (by decide) f lift seed (by change 5406714≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S Az deg onF many agree forced gap).trans gapPlan62_deg
          ·
            by_cases h_5423097 : f.WF ≤ 5423097
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan63 _ _ gapPlan63_q1 (by decide) f lift seed (by change 5414906≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S Az deg onF many agree forced gap).trans gapPlan63_deg
            ·
              by_cases h_5431289 : f.WF ≤ 5431289
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan64 _ _ gapPlan64_q1 (by decide) f lift seed (by change 5423098≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S Az deg onF many agree forced gap).trans gapPlan64_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan65 _ _ gapPlan65_q1 (by decide) f lift seed (by change 5431290≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S Az deg onF many agree forced gap).trans gapPlan65_deg
        ·
          by_cases h_5457913 : f.WF ≤ 5457913
          ·
            by_cases h_5445625 : f.WF ≤ 5445625
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan66 _ _ gapPlan66_q1 (by decide) f lift seed (by change 5439482≤f.WF; omega) (by change f.WF≤5445625; omega) ncap S Az deg onF many agree forced gap).trans gapPlan66_deg
            ·
              by_cases h_5451769 : f.WF ≤ 5451769
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan67 _ _ gapPlan67_q1 (by decide) f lift seed (by change 5445626≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S Az deg onF many agree forced gap).trans gapPlan67_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan68 _ _ gapPlan68_q1 (by decide) f lift seed (by change 5451770≤f.WF; omega) (by change f.WF≤5457913; omega) ncap S Az deg onF many agree forced gap).trans gapPlan68_deg
          ·
            by_cases h_5462009 : f.WF ≤ 5462009
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan69 _ _ gapPlan69_q1 (by decide) f lift seed (by change 5457914≤f.WF; omega) (by change f.WF≤5462009; omega) ncap S Az deg onF many agree forced gap).trans gapPlan69_deg
            ·
              by_cases h_5466105 : f.WF ≤ 5466105
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan70 _ _ gapPlan70_q1 (by decide) f lift seed (by change 5462010≤f.WF; omega) (by change f.WF≤5466105; omega) ncap S Az deg onF many agree forced gap).trans gapPlan70_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan71 _ _ gapPlan71_q1 (by decide) f lift seed (by change 5466106≤f.WF; omega) (by change f.WF≤5470201; omega) ncap S Az deg onF many agree forced gap).trans gapPlan71_deg
    ·
      by_cases h_5500921 : f.WF ≤ 5500921
      ·
        by_cases h_5487609 : f.WF ≤ 5487609
        ·
          by_cases h_5478393 : f.WF ≤ 5478393
          ·
            by_cases h_5474297 : f.WF ≤ 5474297
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan72 _ _ gapPlan72_q1 (by decide) f lift seed (by change 5470202≤f.WF; omega) (by change f.WF≤5474297; omega) ncap S Az deg onF many agree forced gap).trans gapPlan72_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan73 _ _ gapPlan73_q1 (by decide) f lift seed (by change 5474298≤f.WF; omega) (by change f.WF≤5478393; omega) ncap S Az deg onF many agree forced gap).trans gapPlan73_deg
          ·
            by_cases h_5481465 : f.WF ≤ 5481465
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan74 _ _ gapPlan74_q1 (by decide) f lift seed (by change 5478394≤f.WF; omega) (by change f.WF≤5481465; omega) ncap S Az deg onF many agree forced gap).trans gapPlan74_deg
            ·
              by_cases h_5484537 : f.WF ≤ 5484537
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan75 _ _ gapPlan75_q1 (by decide) f lift seed (by change 5481466≤f.WF; omega) (by change f.WF≤5484537; omega) ncap S Az deg onF many agree forced gap).trans gapPlan75_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan76 _ _ gapPlan76_q1 (by decide) f lift seed (by change 5484538≤f.WF; omega) (by change f.WF≤5487609; omega) ncap S Az deg onF many agree forced gap).trans gapPlan76_deg
        ·
          by_cases h_5494777 : f.WF ≤ 5494777
          ·
            by_cases h_5490681 : f.WF ≤ 5490681
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan77 _ _ gapPlan77_q1 (by decide) f lift seed (by change 5487610≤f.WF; omega) (by change f.WF≤5490681; omega) ncap S Az deg onF many agree forced gap).trans gapPlan77_deg
            ·
              by_cases h_5492729 : f.WF ≤ 5492729
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan78 _ _ gapPlan78_q1 (by decide) f lift seed (by change 5490682≤f.WF; omega) (by change f.WF≤5492729; omega) ncap S Az deg onF many agree forced gap).trans gapPlan78_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan79 _ _ gapPlan79_q1 (by decide) f lift seed (by change 5492730≤f.WF; omega) (by change f.WF≤5494777; omega) ncap S Az deg onF many agree forced gap).trans gapPlan79_deg
          ·
            by_cases h_5496825 : f.WF ≤ 5496825
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan80 _ _ gapPlan80_q1 (by decide) f lift seed (by change 5494778≤f.WF; omega) (by change f.WF≤5496825; omega) ncap S Az deg onF many agree forced gap).trans gapPlan80_deg
            ·
              by_cases h_5498873 : f.WF ≤ 5498873
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan81 _ _ gapPlan81_q1 (by decide) f lift seed (by change 5496826≤f.WF; omega) (by change f.WF≤5498873; omega) ncap S Az deg onF many agree forced gap).trans gapPlan81_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan82 _ _ gapPlan82_q1 (by decide) f lift seed (by change 5498874≤f.WF; omega) (by change f.WF≤5500921; omega) ncap S Az deg onF many agree forced gap).trans gapPlan82_deg
      ·
        by_cases h_5509113 : f.WF ≤ 5509113
        ·
          by_cases h_5504505 : f.WF ≤ 5504505
          ·
            by_cases h_5502969 : f.WF ≤ 5502969
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan83 _ _ gapPlan83_q1 (by decide) f lift seed (by change 5500922≤f.WF; omega) (by change f.WF≤5502969; omega) ncap S Az deg onF many agree forced gap).trans gapPlan83_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan84 _ _ gapPlan84_q1 (by decide) f lift seed (by change 5502970≤f.WF; omega) (by change f.WF≤5504505; omega) ncap S Az deg onF many agree forced gap).trans gapPlan84_deg
          ·
            by_cases h_5506041 : f.WF ≤ 5506041
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan85 _ _ gapPlan85_q1 (by decide) f lift seed (by change 5504506≤f.WF; omega) (by change f.WF≤5506041; omega) ncap S Az deg onF many agree forced gap).trans gapPlan85_deg
            ·
              by_cases h_5507577 : f.WF ≤ 5507577
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan86 _ _ gapPlan86_q1 (by decide) f lift seed (by change 5506042≤f.WF; omega) (by change f.WF≤5507577; omega) ncap S Az deg onF many agree forced gap).trans gapPlan86_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan87 _ _ gapPlan87_q1 (by decide) f lift seed (by change 5507578≤f.WF; omega) (by change f.WF≤5509113; omega) ncap S Az deg onF many agree forced gap).trans gapPlan87_deg
        ·
          by_cases h_5512185 : f.WF ≤ 5512185
          ·
            by_cases h_5510137 : f.WF ≤ 5510137
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan88 _ _ gapPlan88_q1 (by decide) f lift seed (by change 5509114≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S Az deg onF many agree forced gap).trans gapPlan88_deg
            ·
              by_cases h_5511161 : f.WF ≤ 5511161
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan89 _ _ gapPlan89_q1 (by decide) f lift seed (by change 5510138≤f.WF; omega) (by change f.WF≤5511161; omega) ncap S Az deg onF many agree forced gap).trans gapPlan89_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan90 _ _ gapPlan90_q1 (by decide) f lift seed (by change 5511162≤f.WF; omega) (by change f.WF≤5512185; omega) ncap S Az deg onF many agree forced gap).trans gapPlan90_deg
          ·
            by_cases h_5513209 : f.WF ≤ 5513209
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan91 _ _ gapPlan91_q1 (by decide) f lift seed (by change 5512186≤f.WF; omega) (by change f.WF≤5513209; omega) ncap S Az deg onF many agree forced gap).trans gapPlan91_deg
            ·
              by_cases h_5514233 : f.WF ≤ 5514233
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan92 _ _ gapPlan92_q1 (by decide) f lift seed (by change 5513210≤f.WF; omega) (by change f.WF≤5514233; omega) ncap S Az deg onF many agree forced gap).trans gapPlan92_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan93 _ _ gapPlan93_q1 (by decide) f lift seed (by change 5514234≤f.WF; omega) (by change f.WF≤5515001; omega) ncap S Az deg onF many agree forced gap).trans gapPlan93_deg
  ·
    by_cases h_5523961 : f.WF ≤ 5523961
    ·
      by_cases h_5521145 : f.WF ≤ 5521145
      ·
        by_cases h_5518329 : f.WF ≤ 5518329
        ·
          by_cases h_5516537 : f.WF ≤ 5516537
          ·
            by_cases h_5515769 : f.WF ≤ 5515769
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan94 _ _ gapPlan94_q1 (by decide) f lift seed (by change 5515002≤f.WF; omega) (by change f.WF≤5515769; omega) ncap S Az deg onF many agree forced gap).trans gapPlan94_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan95 _ _ gapPlan95_q1 (by decide) f lift seed (by change 5515770≤f.WF; omega) (by change f.WF≤5516537; omega) ncap S Az deg onF many agree forced gap).trans gapPlan95_deg
          ·
            by_cases h_5517305 : f.WF ≤ 5517305
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan96 _ _ gapPlan96_q1 (by decide) f lift seed (by change 5516538≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S Az deg onF many agree forced gap).trans gapPlan96_deg
            ·
              by_cases h_5517817 : f.WF ≤ 5517817
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan97 _ _ gapPlan97_q1 (by decide) f lift seed (by change 5517306≤f.WF; omega) (by change f.WF≤5517817; omega) ncap S Az deg onF many agree forced gap).trans gapPlan97_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan98 _ _ gapPlan98_q1 (by decide) f lift seed (by change 5517818≤f.WF; omega) (by change f.WF≤5518329; omega) ncap S Az deg onF many agree forced gap).trans gapPlan98_deg
        ·
          by_cases h_5519865 : f.WF ≤ 5519865
          ·
            by_cases h_5518841 : f.WF ≤ 5518841
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan99 _ _ gapPlan99_q1 (by decide) f lift seed (by change 5518330≤f.WF; omega) (by change f.WF≤5518841; omega) ncap S Az deg onF many agree forced gap).trans gapPlan99_deg
            ·
              by_cases h_5519353 : f.WF ≤ 5519353
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan100 _ _ gapPlan100_q1 (by decide) f lift seed (by change 5518842≤f.WF; omega) (by change f.WF≤5519353; omega) ncap S Az deg onF many agree forced gap).trans gapPlan100_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan101 _ _ gapPlan101_q1 (by decide) f lift seed (by change 5519354≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S Az deg onF many agree forced gap).trans gapPlan101_deg
          ·
            by_cases h_5520377 : f.WF ≤ 5520377
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan102 _ _ gapPlan102_q1 (by decide) f lift seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520377; omega) ncap S Az deg onF many agree forced gap).trans gapPlan102_deg
            ·
              by_cases h_5520761 : f.WF ≤ 5520761
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan103 _ _ gapPlan103_q1 (by decide) f lift seed (by change 5520378≤f.WF; omega) (by change f.WF≤5520761; omega) ncap S Az deg onF many agree forced gap).trans gapPlan103_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan104 _ _ gapPlan104_q1 (by decide) f lift seed (by change 5520762≤f.WF; omega) (by change f.WF≤5521145; omega) ncap S Az deg onF many agree forced gap).trans gapPlan104_deg
      ·
        by_cases h_5522425 : f.WF ≤ 5522425
        ·
          by_cases h_5521657 : f.WF ≤ 5521657
          ·
            by_cases h_5521401 : f.WF ≤ 5521401
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan105 _ _ gapPlan105_q1 (by decide) f lift seed (by change 5521146≤f.WF; omega) (by change f.WF≤5521401; omega) ncap S Az deg onF many agree forced gap).trans gapPlan105_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan106 _ _ gapPlan106_q1 (by decide) f lift seed (by change 5521402≤f.WF; omega) (by change f.WF≤5521657; omega) ncap S Az deg onF many agree forced gap).trans gapPlan106_deg
          ·
            by_cases h_5521913 : f.WF ≤ 5521913
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan107 _ _ gapPlan107_q1 (by decide) f lift seed (by change 5521658≤f.WF; omega) (by change f.WF≤5521913; omega) ncap S Az deg onF many agree forced gap).trans gapPlan107_deg
            ·
              by_cases h_5522169 : f.WF ≤ 5522169
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan108 _ _ gapPlan108_q1 (by decide) f lift seed (by change 5521914≤f.WF; omega) (by change f.WF≤5522169; omega) ncap S Az deg onF many agree forced gap).trans gapPlan108_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan109 _ _ gapPlan109_q1 (by decide) f lift seed (by change 5522170≤f.WF; omega) (by change f.WF≤5522425; omega) ncap S Az deg onF many agree forced gap).trans gapPlan109_deg
        ·
          by_cases h_5523065 : f.WF ≤ 5523065
          ·
            by_cases h_5522681 : f.WF ≤ 5522681
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan110 _ _ gapPlan110_q1 (by decide) f lift seed (by change 5522426≤f.WF; omega) (by change f.WF≤5522681; omega) ncap S Az deg onF many agree forced gap).trans gapPlan110_deg
            ·
              by_cases h_5522873 : f.WF ≤ 5522873
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan111 _ _ gapPlan111_q1 (by decide) f lift seed (by change 5522682≤f.WF; omega) (by change f.WF≤5522873; omega) ncap S Az deg onF many agree forced gap).trans gapPlan111_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan112 _ _ gapPlan112_q1 (by decide) f lift seed (by change 5522874≤f.WF; omega) (by change f.WF≤5523065; omega) ncap S Az deg onF many agree forced gap).trans gapPlan112_deg
          ·
            by_cases h_5523321 : f.WF ≤ 5523321
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan113 _ _ gapPlan113_q1 (by decide) f lift seed (by change 5523066≤f.WF; omega) (by change f.WF≤5523321; omega) ncap S Az deg onF many agree forced gap).trans gapPlan113_deg
            ·
              by_cases h_5523577 : f.WF ≤ 5523577
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan114 _ _ gapPlan114_q1 (by decide) f lift seed (by change 5523322≤f.WF; omega) (by change f.WF≤5523577; omega) ncap S Az deg onF many agree forced gap).trans gapPlan114_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan115 _ _ gapPlan115_q1 (by decide) f lift seed (by change 5523578≤f.WF; omega) (by change f.WF≤5523961; omega) ncap S Az deg onF many agree forced gap).trans gapPlan115_deg
    ·
      by_cases h_5537017 : f.WF ≤ 5537017
      ·
        by_cases h_5527033 : f.WF ≤ 5527033
        ·
          by_cases h_5525241 : f.WF ≤ 5525241
          ·
            by_cases h_5524473 : f.WF ≤ 5524473
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan116 _ _ gapPlan116_q1 (by decide) f lift seed (by change 5523962≤f.WF; omega) (by change f.WF≤5524473; omega) ncap S Az deg onF many agree forced gap).trans gapPlan116_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan117 _ _ gapPlan117_q1 (by decide) f lift seed (by change 5524474≤f.WF; omega) (by change f.WF≤5525241; omega) ncap S Az deg onF many agree forced gap).trans gapPlan117_deg
          ·
            by_cases h_5525753 : f.WF ≤ 5525753
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan118 _ _ gapPlan118_q1 (by decide) f lift seed (by change 5525242≤f.WF; omega) (by change f.WF≤5525753; omega) ncap S Az deg onF many agree forced gap).trans gapPlan118_deg
            ·
              by_cases h_5526265 : f.WF ≤ 5526265
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan119 _ _ gapPlan119_q1 (by decide) f lift seed (by change 5525754≤f.WF; omega) (by change f.WF≤5526265; omega) ncap S Az deg onF many agree forced gap).trans gapPlan119_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan120 _ _ gapPlan120_q1 (by decide) f lift seed (by change 5526266≤f.WF; omega) (by change f.WF≤5527033; omega) ncap S Az deg onF many agree forced gap).trans gapPlan120_deg
        ·
          by_cases h_5529849 : f.WF ≤ 5529849
          ·
            by_cases h_5527801 : f.WF ≤ 5527801
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan121 _ _ gapPlan121_q1 (by decide) f lift seed (by change 5527034≤f.WF; omega) (by change f.WF≤5527801; omega) ncap S Az deg onF many agree forced gap).trans gapPlan121_deg
            ·
              by_cases h_5528825 : f.WF ≤ 5528825
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan122 _ _ gapPlan122_q1 (by decide) f lift seed (by change 5527802≤f.WF; omega) (by change f.WF≤5528825; omega) ncap S Az deg onF many agree forced gap).trans gapPlan122_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan123 _ _ gapPlan123_q1 (by decide) f lift seed (by change 5528826≤f.WF; omega) (by change f.WF≤5529849; omega) ncap S Az deg onF many agree forced gap).trans gapPlan123_deg
          ·
            by_cases h_5531385 : f.WF ≤ 5531385
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan124 _ _ gapPlan124_q1 (by decide) f lift seed (by change 5529850≤f.WF; omega) (by change f.WF≤5531385; omega) ncap S Az deg onF many agree forced gap).trans gapPlan124_deg
            ·
              by_cases h_5532921 : f.WF ≤ 5532921
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan125 _ _ gapPlan125_q1 (by decide) f lift seed (by change 5531386≤f.WF; omega) (by change f.WF≤5532921; omega) ncap S Az deg onF many agree forced gap).trans gapPlan125_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan126 _ _ gapPlan126_q1 (by decide) f lift seed (by change 5532922≤f.WF; omega) (by change f.WF≤5537017; omega) ncap S Az deg onF many agree forced gap).trans gapPlan126_deg
      ·
        by_cases h_5567737 : f.WF ≤ 5567737
        ·
          by_cases h_5543161 : f.WF ≤ 5543161
          ·
            by_cases h_5540089 : f.WF ≤ 5540089
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan127 _ _ gapPlan127_q1 (by decide) f lift seed (by change 5537018≤f.WF; omega) (by change f.WF≤5540089; omega) ncap S Az deg onF many agree forced gap).trans gapPlan127_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan128 _ _ gapPlan128_q1 (by decide) f lift seed (by change 5540090≤f.WF; omega) (by change f.WF≤5543161; omega) ncap S Az deg onF many agree forced gap).trans gapPlan128_deg
          ·
            by_cases h_5551353 : f.WF ≤ 5551353
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan129 _ _ gapPlan129_q1 (by decide) f lift seed (by change 5543162≤f.WF; omega) (by change f.WF≤5551353; omega) ncap S Az deg onF many agree forced gap).trans gapPlan129_deg
            ·
              by_cases h_5559545 : f.WF ≤ 5559545
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan130 _ _ gapPlan130_q1 (by decide) f lift seed (by change 5551354≤f.WF; omega) (by change f.WF≤5559545; omega) ncap S Az deg onF many agree forced gap).trans gapPlan130_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan131 _ _ gapPlan131_q1 (by decide) f lift seed (by change 5559546≤f.WF; omega) (by change f.WF≤5567737; omega) ncap S Az deg onF many agree forced gap).trans gapPlan131_deg
        ·
          by_cases h_5682425 : f.WF ≤ 5682425
          ·
            by_cases h_5584121 : f.WF ≤ 5584121
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan132 _ _ gapPlan132_q1 (by decide) f lift seed (by change 5567738≤f.WF; omega) (by change f.WF≤5584121; omega) ncap S Az deg onF many agree forced gap).trans gapPlan132_deg
            ·
              by_cases h_5616889 : f.WF ≤ 5616889
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan133 _ _ gapPlan133_q1 (by decide) f lift seed (by change 5584122≤f.WF; omega) (by change f.WF≤5616889; omega) ncap S Az deg onF many agree forced gap).trans gapPlan133_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan134 _ _ gapPlan134_q1 (by decide) f lift seed (by change 5616890≤f.WF; omega) (by change f.WF≤5682425; omega) ncap S Az deg onF many agree forced gap).trans gapPlan134_deg
          ·
            by_cases h_5747961 : f.WF ≤ 5747961
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan135 _ _ gapPlan135_q1 (by decide) f lift seed (by change 5682426≤f.WF; omega) (by change f.WF≤5747961; omega) ncap S Az deg onF many agree forced gap).trans gapPlan135_deg
            ·
              by_cases h_5813497 : f.WF ≤ 5813497
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan136 _ _ gapPlan136_q1 (by decide) f lift seed (by change 5747962≤f.WF; omega) (by change f.WF≤5813497; omega) ncap S Az deg onF many agree forced gap).trans gapPlan136_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan137 _ _ gapPlan137_q1 (by decide) f lift seed (by change 5813498≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S Az deg onF many agree forced gap).trans gapPlan137_deg

end ProximityPrize.SubmissionBinaryLower.B6412GapBank
