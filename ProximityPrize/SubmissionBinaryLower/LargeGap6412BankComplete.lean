import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank00
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank01
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank02
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank03
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank04
import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407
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
    (low : 5242874≤f.WF) (high : f.WF≤5397000)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤25000)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481386≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤499990000000000000*q := by
  by_cases h_5396228 : f.WF ≤ 5396228
  ·
    by_cases h_5384927 : f.WF ≤ 5384927
    ·
      by_cases h_5352937 : f.WF ≤ 5352937
      ·
        by_cases h_5309028 : f.WF ≤ 5309028
        ·
          by_cases h_5273568 : f.WF ≤ 5273568
          ·
            by_cases h_5259014 : f.WF ≤ 5259014
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan0 499990000000000000 _ _ gapPlan0_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259014; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan0 999980000000000000 _ _ gapPlan0_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259014; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan1 499990000000000000 _ _ gapPlan1_q1 f seed (by change 5259015≤f.WF; omega) (by change f.WF≤5273568; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan1 999980000000000000 _ _ gapPlan1_q2 f seed (by change 5259015≤f.WF; omega) (by change f.WF≤5273568; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5286673 : f.WF ≤ 5286673
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan2 499990000000000000 _ _ gapPlan2_q1 f seed (by change 5273569≤f.WF; omega) (by change f.WF≤5286673; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan2 999980000000000000 _ _ gapPlan2_q2 f seed (by change 5273569≤f.WF; omega) (by change f.WF≤5286673; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5298455 : f.WF ≤ 5298455
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan3 499990000000000000 _ _ gapPlan3_q1 f seed (by change 5286674≤f.WF; omega) (by change f.WF≤5298455; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan3 999980000000000000 _ _ gapPlan3_q2 f seed (by change 5286674≤f.WF; omega) (by change f.WF≤5298455; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan4 499990000000000000 _ _ gapPlan4_q1 f seed (by change 5298456≤f.WF; omega) (by change f.WF≤5309028; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan4 999980000000000000 _ _ gapPlan4_q2 f seed (by change 5298456≤f.WF; omega) (by change f.WF≤5309028; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5334634 : f.WF ≤ 5334634
          ·
            by_cases h_5318520 : f.WF ≤ 5318520
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan5 499990000000000000 _ _ gapPlan5_q1 f seed (by change 5309029≤f.WF; omega) (by change f.WF≤5318520; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan5 999980000000000000 _ _ gapPlan5_q2 f seed (by change 5309029≤f.WF; omega) (by change f.WF≤5318520; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5327024 : f.WF ≤ 5327024
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan6 499990000000000000 _ _ gapPlan6_q1 f seed (by change 5318521≤f.WF; omega) (by change f.WF≤5327024; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan6 999980000000000000 _ _ gapPlan6_q2 f seed (by change 5318521≤f.WF; omega) (by change f.WF≤5327024; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan7 499990000000000000 _ _ gapPlan7_q1 f seed (by change 5327025≤f.WF; omega) (by change f.WF≤5334634; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan7 999980000000000000 _ _ gapPlan7_q2 f seed (by change 5327025≤f.WF; omega) (by change f.WF≤5334634; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5341432 : f.WF ≤ 5341432
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan8 499990000000000000 _ _ gapPlan8_q1 f seed (by change 5334635≤f.WF; omega) (by change f.WF≤5341432; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan8 999980000000000000 _ _ gapPlan8_q2 f seed (by change 5334635≤f.WF; omega) (by change f.WF≤5341432; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5347517 : f.WF ≤ 5347517
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan9 499990000000000000 _ _ gapPlan9_q1 f seed (by change 5341433≤f.WF; omega) (by change f.WF≤5347517; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan9 999980000000000000 _ _ gapPlan9_q2 f seed (by change 5341433≤f.WF; omega) (by change f.WF≤5347517; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan10 499990000000000000 _ _ gapPlan10_q1 f seed (by change 5347518≤f.WF; omega) (by change f.WF≤5352937; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan10 999980000000000000 _ _ gapPlan10_q2 f seed (by change 5347518≤f.WF; omega) (by change f.WF≤5352937; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5372479 : f.WF ≤ 5372479
        ·
          by_cases h_5362114 : f.WF ≤ 5362114
          ·
            by_cases h_5357784 : f.WF ≤ 5357784
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan11 499990000000000000 _ _ gapPlan11_q1 f seed (by change 5352938≤f.WF; omega) (by change f.WF≤5357784; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan11 999980000000000000 _ _ gapPlan11_q2 f seed (by change 5352938≤f.WF; omega) (by change f.WF≤5357784; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan12 499990000000000000 _ _ gapPlan12_q1 f seed (by change 5357785≤f.WF; omega) (by change f.WF≤5362114; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan12 999980000000000000 _ _ gapPlan12_q2 f seed (by change 5357785≤f.WF; omega) (by change f.WF≤5362114; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5365977 : f.WF ≤ 5365977
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan13 499990000000000000 _ _ gapPlan13_q1 f seed (by change 5362115≤f.WF; omega) (by change f.WF≤5365977; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan13 999980000000000000 _ _ gapPlan13_q2 f seed (by change 5362115≤f.WF; omega) (by change f.WF≤5365977; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5369418 : f.WF ≤ 5369418
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan14 499990000000000000 _ _ gapPlan14_q1 f seed (by change 5365978≤f.WF; omega) (by change f.WF≤5369418; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan14 999980000000000000 _ _ gapPlan14_q2 f seed (by change 5365978≤f.WF; omega) (by change f.WF≤5369418; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan15 499990000000000000 _ _ gapPlan15_q1 f seed (by change 5369419≤f.WF; omega) (by change f.WF≤5372479; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan15 999980000000000000 _ _ gapPlan15_q2 f seed (by change 5369419≤f.WF; omega) (by change f.WF≤5372479; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5379782 : f.WF ≤ 5379782
          ·
            by_cases h_5375199 : f.WF ≤ 5375199
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan16 499990000000000000 _ _ gapPlan16_q1 f seed (by change 5372480≤f.WF; omega) (by change f.WF≤5375199; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan16 999980000000000000 _ _ gapPlan16_q2 f seed (by change 5372480≤f.WF; omega) (by change f.WF≤5375199; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5377621 : f.WF ≤ 5377621
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan17 499990000000000000 _ _ gapPlan17_q1 f seed (by change 5375200≤f.WF; omega) (by change f.WF≤5377621; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan17 999980000000000000 _ _ gapPlan17_q2 f seed (by change 5375200≤f.WF; omega) (by change f.WF≤5377621; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan18 499990000000000000 _ _ gapPlan18_q1 f seed (by change 5377622≤f.WF; omega) (by change f.WF≤5379782; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan18 999980000000000000 _ _ gapPlan18_q2 f seed (by change 5377622≤f.WF; omega) (by change f.WF≤5379782; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5381701 : f.WF ≤ 5381701
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan19 499990000000000000 _ _ gapPlan19_q1 f seed (by change 5379783≤f.WF; omega) (by change f.WF≤5381701; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan19 999980000000000000 _ _ gapPlan19_q2 f seed (by change 5379783≤f.WF; omega) (by change f.WF≤5381701; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5383413 : f.WF ≤ 5383413
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan20 499990000000000000 _ _ gapPlan20_q1 f seed (by change 5381702≤f.WF; omega) (by change f.WF≤5383413; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan20 999980000000000000 _ _ gapPlan20_q2 f seed (by change 5381702≤f.WF; omega) (by change f.WF≤5383413; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan21 499990000000000000 _ _ gapPlan21_q1 f seed (by change 5383414≤f.WF; omega) (by change f.WF≤5384927; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan21 999980000000000000 _ _ gapPlan21_q2 f seed (by change 5383414≤f.WF; omega) (by change f.WF≤5384927; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5393786 : f.WF ≤ 5393786
      ·
        by_cases h_5390361 : f.WF ≤ 5390361
        ·
          by_cases h_5387494 : f.WF ≤ 5387494
          ·
            by_cases h_5386284 : f.WF ≤ 5386284
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan22 499990000000000000 _ _ gapPlan22_q1 f seed (by change 5384928≤f.WF; omega) (by change f.WF≤5386284; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan22 999980000000000000 _ _ gapPlan22_q2 f seed (by change 5384928≤f.WF; omega) (by change f.WF≤5386284; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan23 499990000000000000 _ _ gapPlan23_q1 f seed (by change 5386285≤f.WF; omega) (by change f.WF≤5387494; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan23 999980000000000000 _ _ gapPlan23_q2 f seed (by change 5386285≤f.WF; omega) (by change f.WF≤5387494; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5388560 : f.WF ≤ 5388560
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan24 499990000000000000 _ _ gapPlan24_q1 f seed (by change 5387495≤f.WF; omega) (by change f.WF≤5388560; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan24 999980000000000000 _ _ gapPlan24_q2 f seed (by change 5387495≤f.WF; omega) (by change f.WF≤5388560; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5389516 : f.WF ≤ 5389516
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan25 499990000000000000 _ _ gapPlan25_q1 f seed (by change 5388561≤f.WF; omega) (by change f.WF≤5389516; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan25 999980000000000000 _ _ gapPlan25_q2 f seed (by change 5388561≤f.WF; omega) (by change f.WF≤5389516; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan26 499990000000000000 _ _ gapPlan26_q1 f seed (by change 5389517≤f.WF; omega) (by change f.WF≤5390361; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan26 999980000000000000 _ _ gapPlan26_q2 f seed (by change 5389517≤f.WF; omega) (by change f.WF≤5390361; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5392384 : f.WF ≤ 5392384
          ·
            by_cases h_5391118 : f.WF ≤ 5391118
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan27 499990000000000000 _ _ gapPlan27_q1 f seed (by change 5390362≤f.WF; omega) (by change f.WF≤5391118; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan27 999980000000000000 _ _ gapPlan27_q2 f seed (by change 5390362≤f.WF; omega) (by change f.WF≤5391118; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5391790 : f.WF ≤ 5391790
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan28 499990000000000000 _ _ gapPlan28_q1 f seed (by change 5391119≤f.WF; omega) (by change f.WF≤5391790; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan28 999980000000000000 _ _ gapPlan28_q2 f seed (by change 5391119≤f.WF; omega) (by change f.WF≤5391790; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan29 499990000000000000 _ _ gapPlan29_q1 f seed (by change 5391791≤f.WF; omega) (by change f.WF≤5392384; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan29 999980000000000000 _ _ gapPlan29_q2 f seed (by change 5391791≤f.WF; omega) (by change f.WF≤5392384; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5392912 : f.WF ≤ 5392912
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan30 499990000000000000 _ _ gapPlan30_q1 f seed (by change 5392385≤f.WF; omega) (by change f.WF≤5392912; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan30 999980000000000000 _ _ gapPlan30_q2 f seed (by change 5392385≤f.WF; omega) (by change f.WF≤5392912; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5393372 : f.WF ≤ 5393372
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan31 499990000000000000 _ _ gapPlan31_q1 f seed (by change 5392913≤f.WF; omega) (by change f.WF≤5393372; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan31 999980000000000000 _ _ gapPlan31_q2 f seed (by change 5392913≤f.WF; omega) (by change f.WF≤5393372; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan32 499990000000000000 _ _ gapPlan32_q1 f seed (by change 5393373≤f.WF; omega) (by change f.WF≤5393786; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan32 999980000000000000 _ _ gapPlan32_q2 f seed (by change 5393373≤f.WF; omega) (by change f.WF≤5393786; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5395294 : f.WF ≤ 5395294
        ·
          by_cases h_5394489 : f.WF ≤ 5394489
          ·
            by_cases h_5394158 : f.WF ≤ 5394158
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan33 499990000000000000 _ _ gapPlan33_q1 f seed (by change 5393787≤f.WF; omega) (by change f.WF≤5394158; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan33 999980000000000000 _ _ gapPlan33_q2 f seed (by change 5393787≤f.WF; omega) (by change f.WF≤5394158; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan34 499990000000000000 _ _ gapPlan34_q1 f seed (by change 5394159≤f.WF; omega) (by change f.WF≤5394489; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan34 999980000000000000 _ _ gapPlan34_q2 f seed (by change 5394159≤f.WF; omega) (by change f.WF≤5394489; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5394787 : f.WF ≤ 5394787
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan35 499990000000000000 _ _ gapPlan35_q1 f seed (by change 5394490≤f.WF; omega) (by change f.WF≤5394787; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan35 999980000000000000 _ _ gapPlan35_q2 f seed (by change 5394490≤f.WF; omega) (by change f.WF≤5394787; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5395054 : f.WF ≤ 5395054
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan36 499990000000000000 _ _ gapPlan36_q1 f seed (by change 5394788≤f.WF; omega) (by change f.WF≤5395054; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan36 999980000000000000 _ _ gapPlan36_q2 f seed (by change 5394788≤f.WF; omega) (by change f.WF≤5395054; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan37 499990000000000000 _ _ gapPlan37_q1 f seed (by change 5395055≤f.WF; omega) (by change f.WF≤5395294; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan37 999980000000000000 _ _ gapPlan37_q2 f seed (by change 5395055≤f.WF; omega) (by change f.WF≤5395294; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5395837 : f.WF ≤ 5395837
          ·
            by_cases h_5395495 : f.WF ≤ 5395495
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan38 499990000000000000 _ _ gapPlan38_q1 f seed (by change 5395295≤f.WF; omega) (by change f.WF≤5395495; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan38 999980000000000000 _ _ gapPlan38_q2 f seed (by change 5395295≤f.WF; omega) (by change f.WF≤5395495; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5395675 : f.WF ≤ 5395675
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan39 499990000000000000 _ _ gapPlan39_q1 f seed (by change 5395496≤f.WF; omega) (by change f.WF≤5395675; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan39 999980000000000000 _ _ gapPlan39_q2 f seed (by change 5395496≤f.WF; omega) (by change f.WF≤5395675; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan40 499990000000000000 _ _ gapPlan40_q1 f seed (by change 5395676≤f.WF; omega) (by change f.WF≤5395837; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan40 999980000000000000 _ _ gapPlan40_q2 f seed (by change 5395676≤f.WF; omega) (by change f.WF≤5395837; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5395983 : f.WF ≤ 5395983
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan41 499990000000000000 _ _ gapPlan41_q1 f seed (by change 5395838≤f.WF; omega) (by change f.WF≤5395983; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan41 999980000000000000 _ _ gapPlan41_q2 f seed (by change 5395838≤f.WF; omega) (by change f.WF≤5395983; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396114 : f.WF ≤ 5396114
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan42 499990000000000000 _ _ gapPlan42_q1 f seed (by change 5395984≤f.WF; omega) (by change f.WF≤5396114; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan42 999980000000000000 _ _ gapPlan42_q2 f seed (by change 5395984≤f.WF; omega) (by change f.WF≤5396114; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan43 499990000000000000 _ _ gapPlan43_q1 f seed (by change 5396115≤f.WF; omega) (by change f.WF≤5396228; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan43 999980000000000000 _ _ gapPlan43_q2 f seed (by change 5396115≤f.WF; omega) (by change f.WF≤5396228; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5396937 : f.WF ≤ 5396937
    ·
      by_cases h_5396779 : f.WF ≤ 5396779
      ·
        by_cases h_5396572 : f.WF ≤ 5396572
        ·
          by_cases h_5396402 : f.WF ≤ 5396402
          ·
            by_cases h_5396323 : f.WF ≤ 5396323
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan44 499990000000000000 _ _ gapPlan44_q1 f seed (by change 5396229≤f.WF; omega) (by change f.WF≤5396323; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan44 999980000000000000 _ _ gapPlan44_q2 f seed (by change 5396229≤f.WF; omega) (by change f.WF≤5396323; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan45 499990000000000000 _ _ gapPlan45_q1 f seed (by change 5396324≤f.WF; omega) (by change f.WF≤5396402; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan45 999980000000000000 _ _ gapPlan45_q2 f seed (by change 5396324≤f.WF; omega) (by change f.WF≤5396402; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5396468 : f.WF ≤ 5396468
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan46 499990000000000000 _ _ gapPlan46_q1 f seed (by change 5396403≤f.WF; omega) (by change f.WF≤5396468; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan46 999980000000000000 _ _ gapPlan46_q2 f seed (by change 5396403≤f.WF; omega) (by change f.WF≤5396468; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396523 : f.WF ≤ 5396523
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan47 499990000000000000 _ _ gapPlan47_q1 f seed (by change 5396469≤f.WF; omega) (by change f.WF≤5396523; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan47 999980000000000000 _ _ gapPlan47_q2 f seed (by change 5396469≤f.WF; omega) (by change f.WF≤5396523; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan48 499990000000000000 _ _ gapPlan48_q1 f seed (by change 5396524≤f.WF; omega) (by change f.WF≤5396572; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan48 999980000000000000 _ _ gapPlan48_q2 f seed (by change 5396524≤f.WF; omega) (by change f.WF≤5396572; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5396692 : f.WF ≤ 5396692
          ·
            by_cases h_5396616 : f.WF ≤ 5396616
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan49 499990000000000000 _ _ gapPlan49_q1 f seed (by change 5396573≤f.WF; omega) (by change f.WF≤5396616; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan49 999980000000000000 _ _ gapPlan49_q2 f seed (by change 5396573≤f.WF; omega) (by change f.WF≤5396616; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396656 : f.WF ≤ 5396656
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan50 499990000000000000 _ _ gapPlan50_q1 f seed (by change 5396617≤f.WF; omega) (by change f.WF≤5396656; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan50 999980000000000000 _ _ gapPlan50_q2 f seed (by change 5396617≤f.WF; omega) (by change f.WF≤5396656; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan51 499990000000000000 _ _ gapPlan51_q1 f seed (by change 5396657≤f.WF; omega) (by change f.WF≤5396692; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan51 999980000000000000 _ _ gapPlan51_q2 f seed (by change 5396657≤f.WF; omega) (by change f.WF≤5396692; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5396724 : f.WF ≤ 5396724
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan52 499990000000000000 _ _ gapPlan52_q1 f seed (by change 5396693≤f.WF; omega) (by change f.WF≤5396724; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan52 999980000000000000 _ _ gapPlan52_q2 f seed (by change 5396693≤f.WF; omega) (by change f.WF≤5396724; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396753 : f.WF ≤ 5396753
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan53 499990000000000000 _ _ gapPlan53_q1 f seed (by change 5396725≤f.WF; omega) (by change f.WF≤5396753; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan53 999980000000000000 _ _ gapPlan53_q2 f seed (by change 5396725≤f.WF; omega) (by change f.WF≤5396753; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan54 499990000000000000 _ _ gapPlan54_q1 f seed (by change 5396754≤f.WF; omega) (by change f.WF≤5396779; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan54 999980000000000000 _ _ gapPlan54_q2 f seed (by change 5396754≤f.WF; omega) (by change f.WF≤5396779; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5396874 : f.WF ≤ 5396874
        ·
          by_cases h_5396823 : f.WF ≤ 5396823
          ·
            by_cases h_5396802 : f.WF ≤ 5396802
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan55 499990000000000000 _ _ gapPlan55_q1 f seed (by change 5396780≤f.WF; omega) (by change f.WF≤5396802; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan55 999980000000000000 _ _ gapPlan55_q2 f seed (by change 5396780≤f.WF; omega) (by change f.WF≤5396802; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan56 499990000000000000 _ _ gapPlan56_q1 f seed (by change 5396803≤f.WF; omega) (by change f.WF≤5396823; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan56 999980000000000000 _ _ gapPlan56_q2 f seed (by change 5396803≤f.WF; omega) (by change f.WF≤5396823; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5396842 : f.WF ≤ 5396842
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan57 499990000000000000 _ _ gapPlan57_q1 f seed (by change 5396824≤f.WF; omega) (by change f.WF≤5396842; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan57 999980000000000000 _ _ gapPlan57_q2 f seed (by change 5396824≤f.WF; omega) (by change f.WF≤5396842; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396859 : f.WF ≤ 5396859
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan58 499990000000000000 _ _ gapPlan58_q1 f seed (by change 5396843≤f.WF; omega) (by change f.WF≤5396859; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan58 999980000000000000 _ _ gapPlan58_q2 f seed (by change 5396843≤f.WF; omega) (by change f.WF≤5396859; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan59 499990000000000000 _ _ gapPlan59_q1 f seed (by change 5396860≤f.WF; omega) (by change f.WF≤5396874; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan59 999980000000000000 _ _ gapPlan59_q2 f seed (by change 5396860≤f.WF; omega) (by change f.WF≤5396874; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5396910 : f.WF ≤ 5396910
          ·
            by_cases h_5396887 : f.WF ≤ 5396887
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan60 499990000000000000 _ _ gapPlan60_q1 f seed (by change 5396875≤f.WF; omega) (by change f.WF≤5396887; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan60 999980000000000000 _ _ gapPlan60_q2 f seed (by change 5396875≤f.WF; omega) (by change f.WF≤5396887; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396899 : f.WF ≤ 5396899
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan61 499990000000000000 _ _ gapPlan61_q1 f seed (by change 5396888≤f.WF; omega) (by change f.WF≤5396899; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan61 999980000000000000 _ _ gapPlan61_q2 f seed (by change 5396888≤f.WF; omega) (by change f.WF≤5396899; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan62 499990000000000000 _ _ gapPlan62_q1 f seed (by change 5396900≤f.WF; omega) (by change f.WF≤5396910; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan62 999980000000000000 _ _ gapPlan62_q2 f seed (by change 5396900≤f.WF; omega) (by change f.WF≤5396910; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5396920 : f.WF ≤ 5396920
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan63 499990000000000000 _ _ gapPlan63_q1 f seed (by change 5396911≤f.WF; omega) (by change f.WF≤5396920; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan63 999980000000000000 _ _ gapPlan63_q2 f seed (by change 5396911≤f.WF; omega) (by change f.WF≤5396920; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396929 : f.WF ≤ 5396929
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan64 499990000000000000 _ _ gapPlan64_q1 f seed (by change 5396921≤f.WF; omega) (by change f.WF≤5396929; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan64 999980000000000000 _ _ gapPlan64_q2 f seed (by change 5396921≤f.WF; omega) (by change f.WF≤5396929; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan65 499990000000000000 _ _ gapPlan65_q1 f seed (by change 5396930≤f.WF; omega) (by change f.WF≤5396937; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan65 999980000000000000 _ _ gapPlan65_q2 f seed (by change 5396930≤f.WF; omega) (by change f.WF≤5396937; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5396985 : f.WF ≤ 5396985
      ·
        by_cases h_5396966 : f.WF ≤ 5396966
        ·
          by_cases h_5396950 : f.WF ≤ 5396950
          ·
            by_cases h_5396944 : f.WF ≤ 5396944
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan66 499990000000000000 _ _ gapPlan66_q1 f seed (by change 5396938≤f.WF; omega) (by change f.WF≤5396944; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan66 999980000000000000 _ _ gapPlan66_q2 f seed (by change 5396938≤f.WF; omega) (by change f.WF≤5396944; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan67 499990000000000000 _ _ gapPlan67_q1 f seed (by change 5396945≤f.WF; omega) (by change f.WF≤5396950; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan67 999980000000000000 _ _ gapPlan67_q2 f seed (by change 5396945≤f.WF; omega) (by change f.WF≤5396950; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5396956 : f.WF ≤ 5396956
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan68 499990000000000000 _ _ gapPlan68_q1 f seed (by change 5396951≤f.WF; omega) (by change f.WF≤5396956; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan68 999980000000000000 _ _ gapPlan68_q2 f seed (by change 5396951≤f.WF; omega) (by change f.WF≤5396956; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396961 : f.WF ≤ 5396961
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan69 499990000000000000 _ _ gapPlan69_q1 f seed (by change 5396957≤f.WF; omega) (by change f.WF≤5396961; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan69 999980000000000000 _ _ gapPlan69_q2 f seed (by change 5396957≤f.WF; omega) (by change f.WF≤5396961; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan70 499990000000000000 _ _ gapPlan70_q1 f seed (by change 5396962≤f.WF; omega) (by change f.WF≤5396966; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan70 999980000000000000 _ _ gapPlan70_q2 f seed (by change 5396962≤f.WF; omega) (by change f.WF≤5396966; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5396977 : f.WF ≤ 5396977
          ·
            by_cases h_5396970 : f.WF ≤ 5396970
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan71 499990000000000000 _ _ gapPlan71_q1 f seed (by change 5396967≤f.WF; omega) (by change f.WF≤5396970; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan71 999980000000000000 _ _ gapPlan71_q2 f seed (by change 5396967≤f.WF; omega) (by change f.WF≤5396970; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396974 : f.WF ≤ 5396974
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan72 499990000000000000 _ _ gapPlan72_q1 f seed (by change 5396971≤f.WF; omega) (by change f.WF≤5396974; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan72 999980000000000000 _ _ gapPlan72_q2 f seed (by change 5396971≤f.WF; omega) (by change f.WF≤5396974; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan73 499990000000000000 _ _ gapPlan73_q1 f seed (by change 5396975≤f.WF; omega) (by change f.WF≤5396977; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan73 999980000000000000 _ _ gapPlan73_q2 f seed (by change 5396975≤f.WF; omega) (by change f.WF≤5396977; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5396980 : f.WF ≤ 5396980
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan74 499990000000000000 _ _ gapPlan74_q1 f seed (by change 5396978≤f.WF; omega) (by change f.WF≤5396980; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan74 999980000000000000 _ _ gapPlan74_q2 f seed (by change 5396978≤f.WF; omega) (by change f.WF≤5396980; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396983 : f.WF ≤ 5396983
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan75 499990000000000000 _ _ gapPlan75_q1 f seed (by change 5396981≤f.WF; omega) (by change f.WF≤5396983; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan75 999980000000000000 _ _ gapPlan75_q2 f seed (by change 5396981≤f.WF; omega) (by change f.WF≤5396983; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan76 499990000000000000 _ _ gapPlan76_q1 f seed (by change 5396984≤f.WF; omega) (by change f.WF≤5396985; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan76 999980000000000000 _ _ gapPlan76_q2 f seed (by change 5396984≤f.WF; omega) (by change f.WF≤5396985; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5396994 : f.WF ≤ 5396994
        ·
          by_cases h_5396989 : f.WF ≤ 5396989
          ·
            by_cases h_5396987 : f.WF ≤ 5396987
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan77 499990000000000000 _ _ gapPlan77_q1 f seed (by change 5396986≤f.WF; omega) (by change f.WF≤5396987; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan77 999980000000000000 _ _ gapPlan77_q2 f seed (by change 5396986≤f.WF; omega) (by change f.WF≤5396987; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan78 499990000000000000 _ _ gapPlan78_q1 f seed (by change 5396988≤f.WF; omega) (by change f.WF≤5396989; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan78 999980000000000000 _ _ gapPlan78_q2 f seed (by change 5396988≤f.WF; omega) (by change f.WF≤5396989; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5396991 : f.WF ≤ 5396991
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan79 499990000000000000 _ _ gapPlan79_q1 f seed (by change 5396990≤f.WF; omega) (by change f.WF≤5396991; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan79 999980000000000000 _ _ gapPlan79_q2 f seed (by change 5396990≤f.WF; omega) (by change f.WF≤5396991; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396993 : f.WF ≤ 5396993
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan80 499990000000000000 _ _ gapPlan80_q1 f seed (by change 5396992≤f.WF; omega) (by change f.WF≤5396993; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan80 999980000000000000 _ _ gapPlan80_q2 f seed (by change 5396992≤f.WF; omega) (by change f.WF≤5396993; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan81 499990000000000000 _ _ gapPlan81_q1 f seed (by change 5396994≤f.WF; omega) (by change f.WF≤5396994; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan81 999980000000000000 _ _ gapPlan81_q2 f seed (by change 5396994≤f.WF; omega) (by change f.WF≤5396994; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5396997 : f.WF ≤ 5396997
          ·
            by_cases h_5396995 : f.WF ≤ 5396995
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan82 499990000000000000 _ _ gapPlan82_q1 f seed (by change 5396995≤f.WF; omega) (by change f.WF≤5396995; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan82 999980000000000000 _ _ gapPlan82_q2 f seed (by change 5396995≤f.WF; omega) (by change f.WF≤5396995; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396996 : f.WF ≤ 5396996
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan83 499990000000000000 _ _ gapPlan83_q1 f seed (by change 5396996≤f.WF; omega) (by change f.WF≤5396996; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan83 999980000000000000 _ _ gapPlan83_q2 f seed (by change 5396996≤f.WF; omega) (by change f.WF≤5396996; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan84 499990000000000000 _ _ gapPlan84_q1 f seed (by change 5396997≤f.WF; omega) (by change f.WF≤5396997; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan84 999980000000000000 _ _ gapPlan84_q2 f seed (by change 5396997≤f.WF; omega) (by change f.WF≤5396997; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5396998 : f.WF ≤ 5396998
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan85 499990000000000000 _ _ gapPlan85_q1 f seed (by change 5396998≤f.WF; omega) (by change f.WF≤5396998; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan85 999980000000000000 _ _ gapPlan85_q2 f seed (by change 5396998≤f.WF; omega) (by change f.WF≤5396998; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5396999 : f.WF ≤ 5396999
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan86 499990000000000000 _ _ gapPlan86_q1 f seed (by change 5396999≤f.WF; omega) (by change f.WF≤5396999; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan86 999980000000000000 _ _ gapPlan86_q2 f seed (by change 5396999≤f.WF; omega) (by change f.WF≤5396999; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan87 499990000000000000 _ _ gapPlan87_q1 f seed (by change 5397000≤f.WF; omega) (by change f.WF≤5397000; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan87 999980000000000000 _ _ gapPlan87_q2 f seed (by change 5397000≤f.WF; omega) (by change f.WF≤5397000; omega) ncap S P Az deg onF many agree bad forced gap

theorem band1OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5397000)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 25000)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481386 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases h_5396228 : f.WF ≤ 5396228
  ·
    by_cases h_5384927 : f.WF ≤ 5384927
    ·
      by_cases h_5352937 : f.WF ≤ 5352937
      ·
        by_cases h_5309028 : f.WF ≤ 5309028
        ·
          by_cases h_5273568 : f.WF ≤ 5273568
          ·
            by_cases h_5259014 : f.WF ≤ 5259014
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan0 _ _ gapPlan0_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259014; omega) ncap S Az deg onF many agree forced gap).trans gapPlan0_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan1 _ _ gapPlan1_q1 (by decide) f lift seed (by change 5259015≤f.WF; omega) (by change f.WF≤5273568; omega) ncap S Az deg onF many agree forced gap).trans gapPlan1_deg
          ·
            by_cases h_5286673 : f.WF ≤ 5286673
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan2 _ _ gapPlan2_q1 (by decide) f lift seed (by change 5273569≤f.WF; omega) (by change f.WF≤5286673; omega) ncap S Az deg onF many agree forced gap).trans gapPlan2_deg
            ·
              by_cases h_5298455 : f.WF ≤ 5298455
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan3 _ _ gapPlan3_q1 (by decide) f lift seed (by change 5286674≤f.WF; omega) (by change f.WF≤5298455; omega) ncap S Az deg onF many agree forced gap).trans gapPlan3_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan4 _ _ gapPlan4_q1 (by decide) f lift seed (by change 5298456≤f.WF; omega) (by change f.WF≤5309028; omega) ncap S Az deg onF many agree forced gap).trans gapPlan4_deg
        ·
          by_cases h_5334634 : f.WF ≤ 5334634
          ·
            by_cases h_5318520 : f.WF ≤ 5318520
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan5 _ _ gapPlan5_q1 (by decide) f lift seed (by change 5309029≤f.WF; omega) (by change f.WF≤5318520; omega) ncap S Az deg onF many agree forced gap).trans gapPlan5_deg
            ·
              by_cases h_5327024 : f.WF ≤ 5327024
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan6 _ _ gapPlan6_q1 (by decide) f lift seed (by change 5318521≤f.WF; omega) (by change f.WF≤5327024; omega) ncap S Az deg onF many agree forced gap).trans gapPlan6_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan7 _ _ gapPlan7_q1 (by decide) f lift seed (by change 5327025≤f.WF; omega) (by change f.WF≤5334634; omega) ncap S Az deg onF many agree forced gap).trans gapPlan7_deg
          ·
            by_cases h_5341432 : f.WF ≤ 5341432
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan8 _ _ gapPlan8_q1 (by decide) f lift seed (by change 5334635≤f.WF; omega) (by change f.WF≤5341432; omega) ncap S Az deg onF many agree forced gap).trans gapPlan8_deg
            ·
              by_cases h_5347517 : f.WF ≤ 5347517
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan9 _ _ gapPlan9_q1 (by decide) f lift seed (by change 5341433≤f.WF; omega) (by change f.WF≤5347517; omega) ncap S Az deg onF many agree forced gap).trans gapPlan9_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan10 _ _ gapPlan10_q1 (by decide) f lift seed (by change 5347518≤f.WF; omega) (by change f.WF≤5352937; omega) ncap S Az deg onF many agree forced gap).trans gapPlan10_deg
      ·
        by_cases h_5372479 : f.WF ≤ 5372479
        ·
          by_cases h_5362114 : f.WF ≤ 5362114
          ·
            by_cases h_5357784 : f.WF ≤ 5357784
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan11 _ _ gapPlan11_q1 (by decide) f lift seed (by change 5352938≤f.WF; omega) (by change f.WF≤5357784; omega) ncap S Az deg onF many agree forced gap).trans gapPlan11_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan12 _ _ gapPlan12_q1 (by decide) f lift seed (by change 5357785≤f.WF; omega) (by change f.WF≤5362114; omega) ncap S Az deg onF many agree forced gap).trans gapPlan12_deg
          ·
            by_cases h_5365977 : f.WF ≤ 5365977
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan13 _ _ gapPlan13_q1 (by decide) f lift seed (by change 5362115≤f.WF; omega) (by change f.WF≤5365977; omega) ncap S Az deg onF many agree forced gap).trans gapPlan13_deg
            ·
              by_cases h_5369418 : f.WF ≤ 5369418
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan14 _ _ gapPlan14_q1 (by decide) f lift seed (by change 5365978≤f.WF; omega) (by change f.WF≤5369418; omega) ncap S Az deg onF many agree forced gap).trans gapPlan14_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan15 _ _ gapPlan15_q1 (by decide) f lift seed (by change 5369419≤f.WF; omega) (by change f.WF≤5372479; omega) ncap S Az deg onF many agree forced gap).trans gapPlan15_deg
        ·
          by_cases h_5379782 : f.WF ≤ 5379782
          ·
            by_cases h_5375199 : f.WF ≤ 5375199
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan16 _ _ gapPlan16_q1 (by decide) f lift seed (by change 5372480≤f.WF; omega) (by change f.WF≤5375199; omega) ncap S Az deg onF many agree forced gap).trans gapPlan16_deg
            ·
              by_cases h_5377621 : f.WF ≤ 5377621
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan17 _ _ gapPlan17_q1 (by decide) f lift seed (by change 5375200≤f.WF; omega) (by change f.WF≤5377621; omega) ncap S Az deg onF many agree forced gap).trans gapPlan17_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan18 _ _ gapPlan18_q1 (by decide) f lift seed (by change 5377622≤f.WF; omega) (by change f.WF≤5379782; omega) ncap S Az deg onF many agree forced gap).trans gapPlan18_deg
          ·
            by_cases h_5381701 : f.WF ≤ 5381701
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan19 _ _ gapPlan19_q1 (by decide) f lift seed (by change 5379783≤f.WF; omega) (by change f.WF≤5381701; omega) ncap S Az deg onF many agree forced gap).trans gapPlan19_deg
            ·
              by_cases h_5383413 : f.WF ≤ 5383413
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan20 _ _ gapPlan20_q1 (by decide) f lift seed (by change 5381702≤f.WF; omega) (by change f.WF≤5383413; omega) ncap S Az deg onF many agree forced gap).trans gapPlan20_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan21 _ _ gapPlan21_q1 (by decide) f lift seed (by change 5383414≤f.WF; omega) (by change f.WF≤5384927; omega) ncap S Az deg onF many agree forced gap).trans gapPlan21_deg
    ·
      by_cases h_5393786 : f.WF ≤ 5393786
      ·
        by_cases h_5390361 : f.WF ≤ 5390361
        ·
          by_cases h_5387494 : f.WF ≤ 5387494
          ·
            by_cases h_5386284 : f.WF ≤ 5386284
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan22 _ _ gapPlan22_q1 (by decide) f lift seed (by change 5384928≤f.WF; omega) (by change f.WF≤5386284; omega) ncap S Az deg onF many agree forced gap).trans gapPlan22_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan23 _ _ gapPlan23_q1 (by decide) f lift seed (by change 5386285≤f.WF; omega) (by change f.WF≤5387494; omega) ncap S Az deg onF many agree forced gap).trans gapPlan23_deg
          ·
            by_cases h_5388560 : f.WF ≤ 5388560
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan24 _ _ gapPlan24_q1 (by decide) f lift seed (by change 5387495≤f.WF; omega) (by change f.WF≤5388560; omega) ncap S Az deg onF many agree forced gap).trans gapPlan24_deg
            ·
              by_cases h_5389516 : f.WF ≤ 5389516
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan25 _ _ gapPlan25_q1 (by decide) f lift seed (by change 5388561≤f.WF; omega) (by change f.WF≤5389516; omega) ncap S Az deg onF many agree forced gap).trans gapPlan25_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan26 _ _ gapPlan26_q1 (by decide) f lift seed (by change 5389517≤f.WF; omega) (by change f.WF≤5390361; omega) ncap S Az deg onF many agree forced gap).trans gapPlan26_deg
        ·
          by_cases h_5392384 : f.WF ≤ 5392384
          ·
            by_cases h_5391118 : f.WF ≤ 5391118
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan27 _ _ gapPlan27_q1 (by decide) f lift seed (by change 5390362≤f.WF; omega) (by change f.WF≤5391118; omega) ncap S Az deg onF many agree forced gap).trans gapPlan27_deg
            ·
              by_cases h_5391790 : f.WF ≤ 5391790
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan28 _ _ gapPlan28_q1 (by decide) f lift seed (by change 5391119≤f.WF; omega) (by change f.WF≤5391790; omega) ncap S Az deg onF many agree forced gap).trans gapPlan28_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan29 _ _ gapPlan29_q1 (by decide) f lift seed (by change 5391791≤f.WF; omega) (by change f.WF≤5392384; omega) ncap S Az deg onF many agree forced gap).trans gapPlan29_deg
          ·
            by_cases h_5392912 : f.WF ≤ 5392912
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan30 _ _ gapPlan30_q1 (by decide) f lift seed (by change 5392385≤f.WF; omega) (by change f.WF≤5392912; omega) ncap S Az deg onF many agree forced gap).trans gapPlan30_deg
            ·
              by_cases h_5393372 : f.WF ≤ 5393372
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan31 _ _ gapPlan31_q1 (by decide) f lift seed (by change 5392913≤f.WF; omega) (by change f.WF≤5393372; omega) ncap S Az deg onF many agree forced gap).trans gapPlan31_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan32 _ _ gapPlan32_q1 (by decide) f lift seed (by change 5393373≤f.WF; omega) (by change f.WF≤5393786; omega) ncap S Az deg onF many agree forced gap).trans gapPlan32_deg
      ·
        by_cases h_5395294 : f.WF ≤ 5395294
        ·
          by_cases h_5394489 : f.WF ≤ 5394489
          ·
            by_cases h_5394158 : f.WF ≤ 5394158
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan33 _ _ gapPlan33_q1 (by decide) f lift seed (by change 5393787≤f.WF; omega) (by change f.WF≤5394158; omega) ncap S Az deg onF many agree forced gap).trans gapPlan33_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan34 _ _ gapPlan34_q1 (by decide) f lift seed (by change 5394159≤f.WF; omega) (by change f.WF≤5394489; omega) ncap S Az deg onF many agree forced gap).trans gapPlan34_deg
          ·
            by_cases h_5394787 : f.WF ≤ 5394787
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan35 _ _ gapPlan35_q1 (by decide) f lift seed (by change 5394490≤f.WF; omega) (by change f.WF≤5394787; omega) ncap S Az deg onF many agree forced gap).trans gapPlan35_deg
            ·
              by_cases h_5395054 : f.WF ≤ 5395054
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan36 _ _ gapPlan36_q1 (by decide) f lift seed (by change 5394788≤f.WF; omega) (by change f.WF≤5395054; omega) ncap S Az deg onF many agree forced gap).trans gapPlan36_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan37 _ _ gapPlan37_q1 (by decide) f lift seed (by change 5395055≤f.WF; omega) (by change f.WF≤5395294; omega) ncap S Az deg onF many agree forced gap).trans gapPlan37_deg
        ·
          by_cases h_5395837 : f.WF ≤ 5395837
          ·
            by_cases h_5395495 : f.WF ≤ 5395495
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan38 _ _ gapPlan38_q1 (by decide) f lift seed (by change 5395295≤f.WF; omega) (by change f.WF≤5395495; omega) ncap S Az deg onF many agree forced gap).trans gapPlan38_deg
            ·
              by_cases h_5395675 : f.WF ≤ 5395675
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan39 _ _ gapPlan39_q1 (by decide) f lift seed (by change 5395496≤f.WF; omega) (by change f.WF≤5395675; omega) ncap S Az deg onF many agree forced gap).trans gapPlan39_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan40 _ _ gapPlan40_q1 (by decide) f lift seed (by change 5395676≤f.WF; omega) (by change f.WF≤5395837; omega) ncap S Az deg onF many agree forced gap).trans gapPlan40_deg
          ·
            by_cases h_5395983 : f.WF ≤ 5395983
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan41 _ _ gapPlan41_q1 (by decide) f lift seed (by change 5395838≤f.WF; omega) (by change f.WF≤5395983; omega) ncap S Az deg onF many agree forced gap).trans gapPlan41_deg
            ·
              by_cases h_5396114 : f.WF ≤ 5396114
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan42 _ _ gapPlan42_q1 (by decide) f lift seed (by change 5395984≤f.WF; omega) (by change f.WF≤5396114; omega) ncap S Az deg onF many agree forced gap).trans gapPlan42_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan43 _ _ gapPlan43_q1 (by decide) f lift seed (by change 5396115≤f.WF; omega) (by change f.WF≤5396228; omega) ncap S Az deg onF many agree forced gap).trans gapPlan43_deg
  ·
    by_cases h_5396937 : f.WF ≤ 5396937
    ·
      by_cases h_5396779 : f.WF ≤ 5396779
      ·
        by_cases h_5396572 : f.WF ≤ 5396572
        ·
          by_cases h_5396402 : f.WF ≤ 5396402
          ·
            by_cases h_5396323 : f.WF ≤ 5396323
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan44 _ _ gapPlan44_q1 (by decide) f lift seed (by change 5396229≤f.WF; omega) (by change f.WF≤5396323; omega) ncap S Az deg onF many agree forced gap).trans gapPlan44_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan45 _ _ gapPlan45_q1 (by decide) f lift seed (by change 5396324≤f.WF; omega) (by change f.WF≤5396402; omega) ncap S Az deg onF many agree forced gap).trans gapPlan45_deg
          ·
            by_cases h_5396468 : f.WF ≤ 5396468
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan46 _ _ gapPlan46_q1 (by decide) f lift seed (by change 5396403≤f.WF; omega) (by change f.WF≤5396468; omega) ncap S Az deg onF many agree forced gap).trans gapPlan46_deg
            ·
              by_cases h_5396523 : f.WF ≤ 5396523
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan47 _ _ gapPlan47_q1 (by decide) f lift seed (by change 5396469≤f.WF; omega) (by change f.WF≤5396523; omega) ncap S Az deg onF many agree forced gap).trans gapPlan47_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan48 _ _ gapPlan48_q1 (by decide) f lift seed (by change 5396524≤f.WF; omega) (by change f.WF≤5396572; omega) ncap S Az deg onF many agree forced gap).trans gapPlan48_deg
        ·
          by_cases h_5396692 : f.WF ≤ 5396692
          ·
            by_cases h_5396616 : f.WF ≤ 5396616
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan49 _ _ gapPlan49_q1 (by decide) f lift seed (by change 5396573≤f.WF; omega) (by change f.WF≤5396616; omega) ncap S Az deg onF many agree forced gap).trans gapPlan49_deg
            ·
              by_cases h_5396656 : f.WF ≤ 5396656
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan50 _ _ gapPlan50_q1 (by decide) f lift seed (by change 5396617≤f.WF; omega) (by change f.WF≤5396656; omega) ncap S Az deg onF many agree forced gap).trans gapPlan50_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan51 _ _ gapPlan51_q1 (by decide) f lift seed (by change 5396657≤f.WF; omega) (by change f.WF≤5396692; omega) ncap S Az deg onF many agree forced gap).trans gapPlan51_deg
          ·
            by_cases h_5396724 : f.WF ≤ 5396724
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan52 _ _ gapPlan52_q1 (by decide) f lift seed (by change 5396693≤f.WF; omega) (by change f.WF≤5396724; omega) ncap S Az deg onF many agree forced gap).trans gapPlan52_deg
            ·
              by_cases h_5396753 : f.WF ≤ 5396753
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan53 _ _ gapPlan53_q1 (by decide) f lift seed (by change 5396725≤f.WF; omega) (by change f.WF≤5396753; omega) ncap S Az deg onF many agree forced gap).trans gapPlan53_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan54 _ _ gapPlan54_q1 (by decide) f lift seed (by change 5396754≤f.WF; omega) (by change f.WF≤5396779; omega) ncap S Az deg onF many agree forced gap).trans gapPlan54_deg
      ·
        by_cases h_5396874 : f.WF ≤ 5396874
        ·
          by_cases h_5396823 : f.WF ≤ 5396823
          ·
            by_cases h_5396802 : f.WF ≤ 5396802
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan55 _ _ gapPlan55_q1 (by decide) f lift seed (by change 5396780≤f.WF; omega) (by change f.WF≤5396802; omega) ncap S Az deg onF many agree forced gap).trans gapPlan55_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan56 _ _ gapPlan56_q1 (by decide) f lift seed (by change 5396803≤f.WF; omega) (by change f.WF≤5396823; omega) ncap S Az deg onF many agree forced gap).trans gapPlan56_deg
          ·
            by_cases h_5396842 : f.WF ≤ 5396842
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan57 _ _ gapPlan57_q1 (by decide) f lift seed (by change 5396824≤f.WF; omega) (by change f.WF≤5396842; omega) ncap S Az deg onF many agree forced gap).trans gapPlan57_deg
            ·
              by_cases h_5396859 : f.WF ≤ 5396859
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan58 _ _ gapPlan58_q1 (by decide) f lift seed (by change 5396843≤f.WF; omega) (by change f.WF≤5396859; omega) ncap S Az deg onF many agree forced gap).trans gapPlan58_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan59 _ _ gapPlan59_q1 (by decide) f lift seed (by change 5396860≤f.WF; omega) (by change f.WF≤5396874; omega) ncap S Az deg onF many agree forced gap).trans gapPlan59_deg
        ·
          by_cases h_5396910 : f.WF ≤ 5396910
          ·
            by_cases h_5396887 : f.WF ≤ 5396887
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan60 _ _ gapPlan60_q1 (by decide) f lift seed (by change 5396875≤f.WF; omega) (by change f.WF≤5396887; omega) ncap S Az deg onF many agree forced gap).trans gapPlan60_deg
            ·
              by_cases h_5396899 : f.WF ≤ 5396899
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan61 _ _ gapPlan61_q1 (by decide) f lift seed (by change 5396888≤f.WF; omega) (by change f.WF≤5396899; omega) ncap S Az deg onF many agree forced gap).trans gapPlan61_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan62 _ _ gapPlan62_q1 (by decide) f lift seed (by change 5396900≤f.WF; omega) (by change f.WF≤5396910; omega) ncap S Az deg onF many agree forced gap).trans gapPlan62_deg
          ·
            by_cases h_5396920 : f.WF ≤ 5396920
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan63 _ _ gapPlan63_q1 (by decide) f lift seed (by change 5396911≤f.WF; omega) (by change f.WF≤5396920; omega) ncap S Az deg onF many agree forced gap).trans gapPlan63_deg
            ·
              by_cases h_5396929 : f.WF ≤ 5396929
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan64 _ _ gapPlan64_q1 (by decide) f lift seed (by change 5396921≤f.WF; omega) (by change f.WF≤5396929; omega) ncap S Az deg onF many agree forced gap).trans gapPlan64_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan65 _ _ gapPlan65_q1 (by decide) f lift seed (by change 5396930≤f.WF; omega) (by change f.WF≤5396937; omega) ncap S Az deg onF many agree forced gap).trans gapPlan65_deg
    ·
      by_cases h_5396985 : f.WF ≤ 5396985
      ·
        by_cases h_5396966 : f.WF ≤ 5396966
        ·
          by_cases h_5396950 : f.WF ≤ 5396950
          ·
            by_cases h_5396944 : f.WF ≤ 5396944
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan66 _ _ gapPlan66_q1 (by decide) f lift seed (by change 5396938≤f.WF; omega) (by change f.WF≤5396944; omega) ncap S Az deg onF many agree forced gap).trans gapPlan66_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan67 _ _ gapPlan67_q1 (by decide) f lift seed (by change 5396945≤f.WF; omega) (by change f.WF≤5396950; omega) ncap S Az deg onF many agree forced gap).trans gapPlan67_deg
          ·
            by_cases h_5396956 : f.WF ≤ 5396956
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan68 _ _ gapPlan68_q1 (by decide) f lift seed (by change 5396951≤f.WF; omega) (by change f.WF≤5396956; omega) ncap S Az deg onF many agree forced gap).trans gapPlan68_deg
            ·
              by_cases h_5396961 : f.WF ≤ 5396961
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan69 _ _ gapPlan69_q1 (by decide) f lift seed (by change 5396957≤f.WF; omega) (by change f.WF≤5396961; omega) ncap S Az deg onF many agree forced gap).trans gapPlan69_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan70 _ _ gapPlan70_q1 (by decide) f lift seed (by change 5396962≤f.WF; omega) (by change f.WF≤5396966; omega) ncap S Az deg onF many agree forced gap).trans gapPlan70_deg
        ·
          by_cases h_5396977 : f.WF ≤ 5396977
          ·
            by_cases h_5396970 : f.WF ≤ 5396970
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan71 _ _ gapPlan71_q1 (by decide) f lift seed (by change 5396967≤f.WF; omega) (by change f.WF≤5396970; omega) ncap S Az deg onF many agree forced gap).trans gapPlan71_deg
            ·
              by_cases h_5396974 : f.WF ≤ 5396974
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan72 _ _ gapPlan72_q1 (by decide) f lift seed (by change 5396971≤f.WF; omega) (by change f.WF≤5396974; omega) ncap S Az deg onF many agree forced gap).trans gapPlan72_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan73 _ _ gapPlan73_q1 (by decide) f lift seed (by change 5396975≤f.WF; omega) (by change f.WF≤5396977; omega) ncap S Az deg onF many agree forced gap).trans gapPlan73_deg
          ·
            by_cases h_5396980 : f.WF ≤ 5396980
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan74 _ _ gapPlan74_q1 (by decide) f lift seed (by change 5396978≤f.WF; omega) (by change f.WF≤5396980; omega) ncap S Az deg onF many agree forced gap).trans gapPlan74_deg
            ·
              by_cases h_5396983 : f.WF ≤ 5396983
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan75 _ _ gapPlan75_q1 (by decide) f lift seed (by change 5396981≤f.WF; omega) (by change f.WF≤5396983; omega) ncap S Az deg onF many agree forced gap).trans gapPlan75_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan76 _ _ gapPlan76_q1 (by decide) f lift seed (by change 5396984≤f.WF; omega) (by change f.WF≤5396985; omega) ncap S Az deg onF many agree forced gap).trans gapPlan76_deg
      ·
        by_cases h_5396994 : f.WF ≤ 5396994
        ·
          by_cases h_5396989 : f.WF ≤ 5396989
          ·
            by_cases h_5396987 : f.WF ≤ 5396987
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan77 _ _ gapPlan77_q1 (by decide) f lift seed (by change 5396986≤f.WF; omega) (by change f.WF≤5396987; omega) ncap S Az deg onF many agree forced gap).trans gapPlan77_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan78 _ _ gapPlan78_q1 (by decide) f lift seed (by change 5396988≤f.WF; omega) (by change f.WF≤5396989; omega) ncap S Az deg onF many agree forced gap).trans gapPlan78_deg
          ·
            by_cases h_5396991 : f.WF ≤ 5396991
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan79 _ _ gapPlan79_q1 (by decide) f lift seed (by change 5396990≤f.WF; omega) (by change f.WF≤5396991; omega) ncap S Az deg onF many agree forced gap).trans gapPlan79_deg
            ·
              by_cases h_5396993 : f.WF ≤ 5396993
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan80 _ _ gapPlan80_q1 (by decide) f lift seed (by change 5396992≤f.WF; omega) (by change f.WF≤5396993; omega) ncap S Az deg onF many agree forced gap).trans gapPlan80_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan81 _ _ gapPlan81_q1 (by decide) f lift seed (by change 5396994≤f.WF; omega) (by change f.WF≤5396994; omega) ncap S Az deg onF many agree forced gap).trans gapPlan81_deg
        ·
          by_cases h_5396997 : f.WF ≤ 5396997
          ·
            by_cases h_5396995 : f.WF ≤ 5396995
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan82 _ _ gapPlan82_q1 (by decide) f lift seed (by change 5396995≤f.WF; omega) (by change f.WF≤5396995; omega) ncap S Az deg onF many agree forced gap).trans gapPlan82_deg
            ·
              by_cases h_5396996 : f.WF ≤ 5396996
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan83 _ _ gapPlan83_q1 (by decide) f lift seed (by change 5396996≤f.WF; omega) (by change f.WF≤5396996; omega) ncap S Az deg onF many agree forced gap).trans gapPlan83_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan84 _ _ gapPlan84_q1 (by decide) f lift seed (by change 5396997≤f.WF; omega) (by change f.WF≤5396997; omega) ncap S Az deg onF many agree forced gap).trans gapPlan84_deg
          ·
            by_cases h_5396998 : f.WF ≤ 5396998
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan85 _ _ gapPlan85_q1 (by decide) f lift seed (by change 5396998≤f.WF; omega) (by change f.WF≤5396998; omega) ncap S Az deg onF many agree forced gap).trans gapPlan85_deg
            ·
              by_cases h_5396999 : f.WF ≤ 5396999
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan86 _ _ gapPlan86_q1 (by decide) f lift seed (by change 5396999≤f.WF; omega) (by change f.WF≤5396999; omega) ncap S Az deg onF many agree forced gap).trans gapPlan86_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan87 _ _ gapPlan87_q1 (by decide) f lift seed (by change 5397000≤f.WF; omega) (by change f.WF≤5397000; omega) ncap S Az deg onF many agree forced gap).trans gapPlan87_deg


section Band2_35000

open B6407IntFarkas B6407NativeLabelAssembly
open B6407HybridP64 (A linePow eval_linePow)
open B6402DimensionBudget B6402ResidualGap B6402LocalMoments BinaryWeightedMultiplicity P64Caps.Weighted P64LineOrder

private theorem charge_gap_b2 (W : ℕ) (k : I → ℕ) (S : Finset I) :
    (W : ℤ) - (wY - 1 : ℕ) - (∑ i ∈ S, charge (k i)) = G_val W k S := by
  have hsum : (∑ i ∈ S, charge (k i)) =
      (((S.filter fun i => k i = 1).card + 3 * (S.filter fun i => k i = 2).card +
        5 * (S.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((S.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : charge (k i) = (if k i = 1 then (1 : ℤ) else 0) + (if k i = 2 then 3 else 0) +
        (if 3 ≤ k i then 5 else 0) - (if k i = 0 then 1 else 0) := by
      unfold charge; split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  unfold G_val
  omega

private theorem endpoint_budget_b2 {p : Plan} {q H : ℕ} {d : Dual}
    (valid : Endpoint p q H d) (k : I → ℕ) (small : ∀ i, k i ≤ 3)
    (S : Finset I) (forced : ∀ i, k i = 3 → i ∈ S)
    (ncap : (Finset.univ.filter fun i => k i = 3).card ≤ 25000)
    (many : 1481386 ≤ S.card)
    (chargeCap : (∑ i ∈ S, charge (k i)) ≤ (p.upper : ℤ) - 1048574 - p.gap) :
    (∑ i, cost p q H (k i)) < capacity p q H := by
  let c := d.ceiling; let s : ℤ := d.saving; let l : ℤ := d.slope; let a : ℤ := d.third
  have one (i : I) :
      12 * cost p q H (k i) ≤ c + (if i ∈ S then -s + l * charge (k i) else 0) + (if k i = 3 then a else 0) := by
    by_cases hi : i ∈ S
    · have h := valid.2.1 ⟨k i, by have := small i; omega⟩
      simp only [hi, ite_true] at ⊢; dsimp only at h; linarith only [h]
    · have h₃ : k i ≠ 3 := fun e => hi (forced i e)
      have h := valid.1 ⟨k i, by have := small i; omega⟩
      simpa [c, hi, h₃] using h
  have fitSum : (∑ i : I, if i ∈ S then -s + l * charge (k i) else 0) =
      (S.card : ℤ) * (-s) + l * (∑ i ∈ S, charge (k i)) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have thirdSum : (∑ i : I, if k i = 3 then a else 0) =
      ((Finset.univ.filter fun i => k i = 3).card : ℤ) * a := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset I)) => one i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, fitSum, thirdSum] at sum
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BinaryIRSProfile.card_index] at sum
  have fs : (1481386 : ℤ) ≤ S.card := by exact_mod_cast many
  have nc : ((Finset.univ.filter fun i => k i = 3).card : ℤ) ≤ 25000 := by exact_mod_cast ncap
  have e := valid.2.2
  change (2097152 : ℤ) * c - 1481386 * s + l * ((p.upper : ℤ) - 1048574 - p.gap) + 25000 * a < 12 * capacity p q H at e
  change 12 * (∑ i, cost p q H (k i)) ≤ (2097152 : ℤ) * c + ((S.card : ℤ) * (-s) +
    l * (∑ i ∈ S, charge (k i))) + ((Finset.univ.filter fun i => k i = 3).card : ℤ) * a at sum
  nlinarith only [sum, e, mul_le_mul_of_nonneg_right fs (show 0 ≤ s by positivity),
    mul_le_mul_of_nonneg_left chargeCap (show 0 ≤ l by positivity),
    mul_le_mul_of_nonneg_right nc (show 0 ≤ a by positivity)]

private theorem height_budget_b2 {p : Plan} {q H : ℕ} (hq : 1 ≤ q) (height : H ≤ 40 * q)
    (k : I → ℕ)
    (lo : (∑ i, cost p q 0 (k i)) < capacity p q 0)
    (hi : (∑ i, cost p q (40 * q) (k i)) < capacity p q (40 * q)) :
    (∑ i, cost p q H (k i)) < capacity p q H := by
  have hpos : (0 : ℤ) < 40 * (q : ℤ) := by positivity
  have capEq : (40 * (q : ℤ)) * capacity p q H = (40 * (q : ℤ) - H) * capacity p q 0 +
      (H : ℤ) * capacity p q (40 * q) := by unfold capacity; push_cast; ring
  have costEq (i : I) : (40 * (q : ℤ)) * cost p q H (k i) =
      (40 * (q : ℤ) - H) * cost p q 0 (k i) + (H : ℤ) * cost p q (40 * q) (k i) := by
    unfold cost; dsimp only; push_cast; ring
  have sumEq := Finset.sum_congr (s₁ := (Finset.univ : Finset I)) rfl (fun i _ => costEq i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at sumEq
  by_contra! h
  have impossible := mul_le_mul_of_nonneg_left h hpos.le
  have h1 : (0 : ℤ) ≤ 40 * (q : ℤ) - H := by omega
  have h2 : (0 : ℤ) ≤ H := by omega
  rcases (show (0 : ℤ) < 40 * (q : ℤ) - H ∨ (0 : ℤ) < H by omega) with ha | hb
  · have hA := mul_lt_mul_of_pos_left lo ha
    have hB := mul_le_mul_of_nonneg_left hi.le h2
    linarith only [impossible, capEq, sumEq, hA, hB]
  · have hA := mul_le_mul_of_nonneg_left lo.le h1
    have hB := mul_lt_mul_of_pos_left hi hb
    linarith only [impossible, capEq, sumEq, hA, hB]

def P64Ticket (p : Plan) (q cap gapHi : ℕ) (lo hi : Dual) (wit : CapWitness) : Prop :=
  p.tilt ≤ p.m ∧ 1 ≤ p.s ∧ 40 * q ≤ p.time * q ∧
  q * (p.weight / (wY - 1)) ≤ p.time * q - 40 * q + 1 ∧
  q * (p.s + 2 * (p.m + 2 * p.tilt)) ≤ p.time * q - 40 * q + 1 ∧
  (p.weight : ℤ) < (2 * (p.m : ℤ) + 3 * p.tilt) * 1481386 -
    p.tilt * ((p.upper : ℤ) - 1048574 - p.gap) ∧
  Endpoint p q 0 lo ∧ Endpoint p q (40 * q) hi ∧
  Binary6407NativeCaps.allowance (p.m - p.tilt) p.degree
    (p.weight + p.s * (p.upper - 1048574)) (p.s * gapHi) q (p.price q) cap wit = true

instance (p : Plan) (q cap gapHi : ℕ) (lo hi : Dual) (wit : CapWitness) :
    Decidable (P64Ticket p q cap gapHi lo hi wit) := by
  unfold P64Ticket; infer_instance

private theorem labels_of_p64_ticket {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (p : Plan) (cap gapHi : ℕ) (lo hi : Dual) (wit : CapWitness)
    (valid : P64Ticket p q cap gapHi lo hi wit)
    (f : Model u₀ u₁ q) (seed : mixed q f.F ≤ 40 * q)
    (low : p.lower ≤ f.WF) (high : f.WF ≤ p.upper)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 25000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, 1481386 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z ∈ S, ∀ i, f.k i = 3 → i ∈ Az z)
    (gap : ∀ z ∈ S, (p.gap : ℤ) ≤ G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z) ≤ gapHi) :
    S.card ≤ cap := by
  classical
  by_cases empty : S.Nonempty
  · obtain ⟨z, zs⟩ := empty
    obtain ⟨dm, ps, t40, gc0, lc0, load, ep0, ep1, chk⟩ := valid
    let H := mixed q f.F
    let T := p.time * q
    have qp : 1 ≤ q := by omega
    have hh : H ≤ 40 * q := seed
    have ht : H ≤ T := hh.trans t40
    have kcap i : f.k i ≤ 3 :=
      BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
    have chargeCap : (∑ i ∈ Az z, charge (f.k i)) ≤ (p.upper : ℤ) - 1048574 - p.gap := by
      have g := (gap z zs).1; rw [← charge_gap_b2] at g; norm_num [wY] at g; omega
    have el := endpoint_budget_b2 ep0 f.k kcap (Az z) (forced z zs) ncap (many z zs) chargeCap
    have eh := endpoint_budget_b2 ep1 f.k kcap (Az z) (forced z zs) ncap (many z zs) chargeCap
    have mid := height_budget_b2 qp hh f.k el eh
    have gc : q * (p.weight / (wY - 1)) ≤ T - H + 1 := by omega
    have lc i : q * (p.s + 2 * mult p.m p.tilt (f.k i)) ≤ T - H + 1 := by
      have y : mult p.m p.tilt (f.k i) ≤ p.m + 2 * p.tilt := by
        unfold mult; have t := Nat.mul_le_mul_right p.tilt (Nat.sub_le 3 (min (f.k i) 3)); omega
      exact (Nat.mul_le_mul_left q (by omega : p.s + 2 * mult p.m p.tilt (f.k i) ≤ p.s + 2 * (p.m + 2 * p.tilt))).trans (by omega)
    have eq (i : I) : cost p q H (f.k i) =
        localSize (mult p.m p.tilt (f.k i)) p.s q T - localSize (mult p.m p.tilt (f.k i) - f.k i) (p.s - 1) q (T - H) := by
      unfold cost localSize; simp only [fmR_eq, fmL_eq, Nat.cast_sub ht]; rfl
    have ce : capacity p q H = sourceSize wY p.weight p.s q T - sourceSize wY (p.weight - p.lower) (p.s - 1) q (T - H) := by
      unfold capacity sourceSize; simp only [fmE_eq, fmG_eq, Nat.cast_sub ht]; rfl
    rw [ce] at mid; simp only [eq] at mid
    have cf := BinaryHighFactor6410.source_mono (d := p.s - 1) (q := q) (T := T - H)
      (by decide : 1 < wY) (Nat.sub_le_sub_left low p.weight)
      ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le p.weight p.lower))).trans gc)
    have budget : _ < sourceSize wY p.weight p.s q T - sourceSize wY (p.weight - f.WF) (p.s - 1) q (T - H) :=
      mid.trans_le (sub_le_sub_left cf _)
    let offset : ℤ := (f.WF : ℤ) - (wY - 1 : ℕ)
    have load' : (p.weight : ℤ) < (2 * (p.m : ℤ) + 3 * p.tilt) * 1481386 - p.tilt * (offset - p.gap) := by
      have e : offset - p.gap ≤ (p.upper : ℤ) - 1048574 - p.gap := by unfold offset; norm_num [wY]; omega
      exact load.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left e (by positivity)) _)
    obtain ⟨G, proper, gW, gT, _, each⟩ :=
      resultant_for_slot (by decide : 1 < wY) ps ht dm BinaryIRSProfile.domain
        (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k f.fc f.F f.eq
        f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
        gc lc budget offset (p.gap : ℤ) (gapHi : ℤ) load'
    let R := resultant f.F G 1 p.s
    have wt₀ := weightedSupportDegree_resultant_le f.F G wY f.WF p.weight 1 p.s f.fw.le gW (by simpa using f.lower)
    have wt₁ : weightedSupportDegree R wY ≤ p.weight + p.s * (f.WF - (wY - 1)) := by
      simpa only [R, Nat.one_mul] using wt₀
    have wt : weightedSupportDegree R wY ≤ p.weight + p.s * (p.upper - 1048574) := by
      have b : p.weight + p.s * (f.WF - (wY - 1)) ≤ p.weight + p.s * (p.upper - 1048574) := by
        rw [show wY - 1 = 1048574 by decide]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left p.s (Nat.sub_le_sub_right high 1048574)) p.weight
      exact wt₁.trans b
    have degree : R.natDegree ≤ p.degree := by
      have c := coeffWeight_le_of_ne R wY R.natDegree
        (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr proper)
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 1048575)).mpr
      rw [Nat.mul_comm R.natDegree]; exact (Nat.le_add_left _ _).trans (c.trans wt)
    have hcap j a : ((R.coeff j).coeff a).natDegree ≤ p.price q := by
      by_cases zero : (R.coeff j).coeff a = 0
      · simp [zero]
      have r := B6402RegularSystem.resultant_weight f.F G q H T p.s le_rfl gT a j
        ((R.coeff j).coeff a).natDegree
        (by change ((R.coeff j).coeff a).coeff ((R.coeff j).coeff a).natDegree ≠ 0
            rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr zero)
      simp only [zero_mul, zero_add, one_mul] at r
      have upper' := Nat.mul_le_mul_left p.s hh
      unfold Plan.price; dsimp [T] at r; omega
    have hloW : wY - 1 ≤ f.WF := f.lower
    have wtZ : (weightedSupportDegree R wY : ℤ) ≤ (p.weight : ℤ) + (p.s : ℤ) * offset := by
      have h1 : ((weightedSupportDegree R wY : ℕ) : ℤ) ≤ ((p.weight + p.s * (f.WF - (wY - 1)) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr wt₁
      unfold offset; push_cast [hloW] at h1 ⊢; linarith
    have eachAt (y : K) (ys : y ∈ S) :=
      each y (P y) (Az y) (deg y ys) (many y ys)
        (fun i hi => by rw [eval_linePow]; exact (agree y ys i).mp hi)
        (onF y ys)
        ((charge_gap_b2 f.WF f.k (Az y)).symm ▸ (gap y ys).1)
        ((charge_gap_b2 f.WF f.k (Az y)).symm ▸ (gap y ys).2)
    have ticket : SliceTicket u₀ u₁ q S P Az cap :=
      SliceTicket.lineOrder R (p.m - p.tilt) p.degree (p.price q)
        (p.weight + p.s * (p.upper - 1048574)) (p.s * gapHi) wit chk proper degree hcap wt
        (fun y ys => (eachAt y ys).1)
        (fun y ys => by
          have hd := (eachAt y ys).2
          have hA : (A : ℤ) = (1481386 : ℕ) := rfl
          rw [hA, Nat.cast_mul]
          linarith only [hd, wtZ])
    exact ticket.card_le hq deg (fun y ys => many y ys) agree bad
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.card_empty]; exact Nat.zero_le _

private theorem scalar_of_p64_ticket {u : I → K} {F₀ : ContactPoly K}
    (p : Plan) (cap gapHi : ℕ) (lo hi : Dual) (wit : CapWitness)
    (valid : P64Ticket p 1 cap gapHi lo hi wit)
    (hsmall : p.price 1 ≤ 200000000000)
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : p.lower ≤ f.WF) (high : f.WF ≤ p.upper)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 25000)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481386 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, (p.gap : ℤ) ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ p.degree := by
  classical
  by_cases empty : S.Nonempty
  · obtain ⟨P₀, hP₀⟩ := empty
    obtain ⟨dm, ps, t40, gc0, lc0, load, ep0, ep1, _⟩ := valid
    let H := mixed 1 f.F
    let T := p.time * 1
    have hh : H ≤ 40 * 1 := seed
    have ht : H ≤ T := hh.trans t40
    have kcap i : f.k i ≤ 3 :=
      BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
    have chargeCap : (∑ i ∈ Az P₀, charge (f.k i)) ≤ (p.upper : ℤ) - 1048574 - p.gap := by
      have g := gap P₀ hP₀; rw [← charge_gap_b2] at g; norm_num [wY] at g; omega
    have el := endpoint_budget_b2 ep0 f.k kcap (Az P₀) (forced P₀ hP₀) ncap (many P₀ hP₀) chargeCap
    have eh := endpoint_budget_b2 ep1 f.k kcap (Az P₀) (forced P₀ hP₀) ncap (many P₀ hP₀) chargeCap
    have mid := height_budget_b2 (by decide) hh f.k el eh
    have gc : 1 * (p.weight / (wY - 1)) ≤ T - H + 1 := by omega
    have lc i : 1 * (p.s + 2 * mult p.m p.tilt (f.k i)) ≤ T - H + 1 := by
      have y : mult p.m p.tilt (f.k i) ≤ p.m + 2 * p.tilt := by
        unfold mult; have t := Nat.mul_le_mul_right p.tilt (Nat.sub_le 3 (min (f.k i) 3)); omega
      exact (Nat.mul_le_mul_left 1 (by omega : p.s + 2 * mult p.m p.tilt (f.k i) ≤ p.s + 2 * (p.m + 2 * p.tilt))).trans (by omega)
    have eq (i : I) : cost p 1 H (f.k i) =
        localSize (mult p.m p.tilt (f.k i)) p.s 1 T - localSize (mult p.m p.tilt (f.k i) - f.k i) (p.s - 1) 1 (T - H) := by
      unfold cost localSize; simp only [fmR_eq, fmL_eq, Nat.cast_sub ht]; rfl
    have ce : capacity p 1 H = sourceSize wY p.weight p.s 1 T - sourceSize wY (p.weight - p.lower) (p.s - 1) 1 (T - H) := by
      unfold capacity sourceSize; simp only [fmE_eq, fmG_eq, Nat.cast_sub ht]; rfl
    rw [ce] at mid; simp only [eq] at mid
    have cf := BinaryHighFactor6410.source_mono (d := p.s - 1) (q := 1) (T := T - H)
      (by decide : 1 < wY) (Nat.sub_le_sub_left low p.weight)
      ((Nat.mul_le_mul_left 1 (Nat.div_le_div_right (Nat.sub_le p.weight p.lower))).trans gc)
    have budget : _ < sourceSize wY p.weight p.s 1 T - sourceSize wY (p.weight - f.WF) (p.s - 1) 1 (T - H) :=
      mid.trans_le (sub_le_sub_left cf _)
    let offset : ℤ := (f.WF : ℤ) - (wY - 1 : ℕ)
    have load' : (p.weight : ℤ) < (2 * (p.m : ℤ) + 3 * p.tilt) * 1481386 - p.tilt * (offset - p.gap) := by
      have e : offset - p.gap ≤ (p.upper : ℤ) - 1048574 - p.gap := by unfold offset; norm_num [wY]; omega
      exact load.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left e (by positivity)) _)
    let Gmax : ℤ := offset + 2097152
    obtain ⟨G, proper, gW, gT, _, each⟩ :=
      resultant_for_slot (by decide : 1 < wY) ps ht dm BinaryIRSProfile.domain
        (linePow u (fun _ => 0) 1) (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k f.fc f.F f.eq
        f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
        gc lc budget offset (p.gap : ℤ) Gmax load'
    let R := resultant f.F G 1 p.s
    have wt₀ := weightedSupportDegree_resultant_le f.F G wY f.WF p.weight 1 p.s f.fw.le gW (by simpa using f.lower)
    have wt : weightedSupportDegree R wY ≤ p.weight + p.s * (p.upper - 1048574) := by
      have b : p.weight + p.s * (f.WF - (wY - 1)) ≤ p.weight + p.s * (p.upper - 1048574) := by
        rw [show wY - 1 = 1048574 by decide]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left p.s (Nat.sub_le_sub_right high 1048574)) p.weight
      have wt₁ : weightedSupportDegree R wY ≤ p.weight + p.s * (f.WF - (wY - 1)) := by simpa only [R, Nat.one_mul] using wt₀
      exact wt₁.trans b
    have degree : R.natDegree ≤ p.degree := by
      have c := coeffWeight_le_of_ne R wY R.natDegree
        (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr proper)
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 1048575)).mpr
      rw [Nat.mul_comm R.natDegree]; exact (Nat.le_add_left _ _).trans (c.trans wt)
    have hcap j a : ((R.coeff j).coeff a).natDegree ≤ p.price 1 := by
      by_cases zero : (R.coeff j).coeff a = 0
      · simp [zero]
      have r := B6402RegularSystem.resultant_weight f.F G 1 H T p.s le_rfl gT a j
        ((R.coeff j).coeff a).natDegree
        (by change ((R.coeff j).coeff a).coeff ((R.coeff j).coeff a).natDegree ≠ 0
            rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr zero)
      simp only [zero_mul, zero_add, one_mul] at r
      have upper' := Nat.mul_le_mul_left p.s hh
      unfold Plan.price; dsimp [T] at r; omega
    have hroom : (∅ : Finset K).card + p.price 1 < Fintype.card K := by
      rw [Finset.card_empty, zero_add, BF64.card_ext3]
      exact hsmall.trans_lt (by norm_num)
    have van (z : K) (_ : z ∉ (∅ : Finset K)) (P : K[X]) (hP : P ∈ S) :
        BCHKSSubstitutionVanish.triEval R z P = 0 := by
      have e : p.gap ≤ offset - ∑ i ∈ Az P, charge (f.k i) :=
        (charge_gap_b2 f.WF f.k (Az P)).symm ▸ gap P hP
      have upper' : offset - ∑ i ∈ Az P, charge (f.k i) ≤ Gmax := by
        have c := (BinaryHighFactor6410.charge_window f.k (Az P)).2
        unfold Gmax; norm_num [N] at c; omega
      have hvanF : evalContact (evalZContact f.F z) P = 0 := by
        rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
      exact (each z P (Az P) (deg P hP) (many P hP)
        (fun i hi => by rw [eval_linePow]; simpa using agree P hP i hi)
        hvanF e upper').1
    exact (B6402ScalarEquation.count R proper (p.price 1) hcap ∅ hroom S van).trans degree
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.card_empty]; exact Nat.zero_le _

private def b2p0 : Plan := ⟨5242874,5260992,35000,1100,290,220,3317731999,60000000⟩
private theorem b2p0_q1 : P64Ticket b2p0 1 80000000000000000 42000 ⟨1530113475374100,0,0,0⟩ ⟨1530330815939700,0,0,0⟩ ⟨true,58,10753814,27015,5258,427553,744488813,5084745763,0,0⟩ := by decide +kernel
private theorem b2p0_q2 : P64Ticket b2p0 2 160000000000000000 42000 ⟨3060226925245800,0,0,0⟩ ⟨3060661606377000,0,0,0⟩ ⟨true,58,10753814,27015,5258,427553,744488813,10169491526,0,0⟩ := by decide +kernel
private theorem b2p0_deg : b2p0.degree ≤ 6118 := by decide +kernel
private def b2p1 : Plan := ⟨5260993,5277609,35000,1100,290,220,3314076259,60000000⟩
private theorem b2p1_q1 : P64Ticket b2p1 1 80000000000000000 42000 ⟨1530113475374100,0,0,0⟩ ⟨1530330815939700,0,0,0⟩ ⟨true,58,10756298,27015,5258,427553,744488813,5084745763,0,0⟩ := by decide +kernel
private theorem b2p1_q2 : P64Ticket b2p1 2 160000000000000000 42000 ⟨3060226925245800,0,0,0⟩ ⟨3060661606377000,0,0,0⟩ ⟨true,58,10756298,27015,5258,427553,744488813,10169491526,0,0⟩ := by decide +kernel
private theorem b2p1_deg : b2p1.degree ≤ 6118 := by decide +kernel
private def b2p2 : Plan := ⟨5277610,5292829,35000,1100,290,220,3310727859,60000000⟩
private theorem b2p2_q1 : P64Ticket b2p2 1 80000000000000000 42000 ⟨1530113475374100,0,0,0⟩ ⟨1530330815939700,0,0,0⟩ ⟨true,58,10758782,27015,5258,427553,744488813,5084745763,0,0⟩ := by decide +kernel
private theorem b2p2_q2 : P64Ticket b2p2 2 160000000000000000 42000 ⟨3060226925245800,0,0,0⟩ ⟨3060661606377000,0,0,0⟩ ⟨true,58,10758782,27015,5258,427553,744488813,10169491526,0,0⟩ := by decide +kernel
private theorem b2p2_deg : b2p2.degree ≤ 6118 := by decide +kernel
private def b2p3 : Plan := ⟨5292830,5306748,35000,1100,290,220,3307665679,60000000⟩
private theorem b2p3_q1 : P64Ticket b2p3 1 80000000000000000 42000 ⟨1530113475374100,0,0,0⟩ ⟨1530330815939700,0,0,0⟩ ⟨true,58,10761266,27015,5258,427553,744488813,5084745763,0,0⟩ := by decide +kernel
private theorem b2p3_q2 : P64Ticket b2p3 2 160000000000000000 42000 ⟨3060226925245800,0,0,0⟩ ⟨3060661606377000,0,0,0⟩ ⟨true,58,10761266,27015,5258,427553,744488813,10169491526,0,0⟩ := by decide +kernel
private theorem b2p3_deg : b2p3.degree ≤ 6118 := by decide +kernel
private def b2p4 : Plan := ⟨5306749,5319457,35000,1100,290,220,3304869699,60000000⟩
private theorem b2p4_q1 : P64Ticket b2p4 1 80000000000000000 42000 ⟨1530113475374100,0,0,0⟩ ⟨1530330815939700,0,0,0⟩ ⟨true,58,10763130,27015,5258,427553,744488813,5084745763,0,0⟩ := by decide +kernel
private theorem b2p4_q2 : P64Ticket b2p4 2 160000000000000000 42000 ⟨3060226925245800,0,0,0⟩ ⟨3060661606377000,0,0,0⟩ ⟨true,58,10763130,27015,5258,427553,744488813,10169491526,0,0⟩ := by decide +kernel
private theorem b2p4_deg : b2p4.degree ≤ 6118 := by decide +kernel
private def b2p5 : Plan := ⟨5319458,5331063,35000,1100,290,220,3302316379,60000000⟩
private theorem b2p5_q1 : P64Ticket b2p5 1 80000000000000000 42000 ⟨1530113475374100,0,0,0⟩ ⟨1530330815939700,0,0,0⟩ ⟨true,58,10764993,27015,5258,427553,744488813,5084745763,0,0⟩ := by decide +kernel
private theorem b2p5_q2 : P64Ticket b2p5 2 160000000000000000 42000 ⟨3060226925245800,0,0,0⟩ ⟨3060661606377000,0,0,0⟩ ⟨true,58,10764993,27015,5258,427553,744488813,10169491526,0,0⟩ := by decide +kernel
private theorem b2p5_deg : b2p5.degree ≤ 6118 := by decide +kernel
private def b2p6 : Plan := ⟨5331064,5341649,35000,1100,290,220,3299987459,60000000⟩
private theorem b2p6_q1 : P64Ticket b2p6 1 80000000000000000 42000 ⟨1530113475374100,0,0,0⟩ ⟨1530330815939700,0,0,0⟩ ⟨true,58,10766856,27015,5258,427553,744488813,5084745763,0,0⟩ := by decide +kernel
private theorem b2p6_q2 : P64Ticket b2p6 2 160000000000000000 42000 ⟨3060226925245800,0,0,0⟩ ⟨3060661606377000,0,0,0⟩ ⟨true,58,10766856,27015,5258,427553,744488813,10169491526,0,0⟩ := by decide +kernel
private theorem b2p6_deg : b2p6.degree ≤ 6118 := by decide +kernel
private def b2p7 : Plan := ⟨5341650,5351291,35000,1100,290,220,3297866219,60000000⟩
private theorem b2p7_q1 : P64Ticket b2p7 1 80000000000000000 42000 ⟨1530113475374100,0,0,0⟩ ⟨1530330815939700,0,0,0⟩ ⟨true,58,10768719,27015,5258,427553,744488813,5084745763,0,0⟩ := by decide +kernel
private theorem b2p7_q2 : P64Ticket b2p7 2 160000000000000000 42000 ⟨3060226925245800,0,0,0⟩ ⟨3060661606377000,0,0,0⟩ ⟨true,58,10768719,27015,5258,427553,744488813,10169491526,0,0⟩ := by decide +kernel
private theorem b2p7_deg : b2p7.degree ≤ 6118 := by decide +kernel
private def b2p8 : Plan := ⟨5351292,5360061,35000,1100,290,220,3295936819,60000000⟩
private theorem b2p8_q1 : P64Ticket b2p8 1 80000000000000000 42000 ⟨1530113475374100,0,0,0⟩ ⟨1530330815939700,0,0,0⟩ ⟨true,58,10769961,27015,5258,427553,744488813,5084745763,0,0⟩ := by decide +kernel
private theorem b2p8_q2 : P64Ticket b2p8 2 160000000000000000 42000 ⟨3060226925245800,0,0,0⟩ ⟨3060661606377000,0,0,0⟩ ⟨true,58,10769961,27015,5258,427553,744488813,10169491526,0,0⟩ := by decide +kernel
private theorem b2p8_deg : b2p8.degree ≤ 6118 := by decide +kernel
private def b2p9 : Plan := ⟨5360062,5368024,35000,1100,290,220,3294184959,60000000⟩
private theorem b2p9_q1 : P64Ticket b2p9 1 80000000000000000 42000 ⟨1530113475374100,0,0,0⟩ ⟨1530330815939700,0,0,0⟩ ⟨true,58,10771203,27015,5258,427553,744488813,5084745763,0,0⟩ := by decide +kernel
private theorem b2p9_q2 : P64Ticket b2p9 2 160000000000000000 42000 ⟨3060226925245800,0,0,0⟩ ⟨3060661606377000,0,0,0⟩ ⟨true,58,10771203,27015,5258,427553,744488813,10169491526,0,0⟩ := by decide +kernel
private theorem b2p9_deg : b2p9.degree ≤ 6118 := by decide +kernel
private def b2p10 : Plan := ⟨5368025,5375261,35000,1100,290,220,3292592819,60000000⟩
private theorem b2p10_q1 : P64Ticket b2p10 1 80000000000000000 42000 ⟨1530113475374100,0,0,0⟩ ⟨1530330815939700,0,0,0⟩ ⟨true,58,10772445,27015,5258,427553,744488813,5084745763,0,0⟩ := by decide +kernel
private theorem b2p10_q2 : P64Ticket b2p10 2 160000000000000000 42000 ⟨3060226925245800,0,0,0⟩ ⟨3060661606377000,0,0,0⟩ ⟨true,58,10772445,27015,5258,427553,744488813,10169491526,0,0⟩ := by decide +kernel
private theorem b2p10_deg : b2p10.degree ≤ 6118 := by decide +kernel
private def b2p11 : Plan := ⟨5375262,5381952,35000,1500,395,250,4480602999,60000000⟩
private theorem b2p11_q1 : P64Ticket b2p11 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110327010,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p11_q2 : P64Ticket b2p11 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110327010,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p11_deg : b2p11.degree ≤ 6118 := by decide +kernel
private def b2p12 : Plan := ⟨5381953,5388398,35000,1500,395,250,4478991499,60000000⟩
private theorem b2p12_q1 : P64Ticket b2p12 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110345693,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p12_q2 : P64Ticket b2p12 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110345693,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p12_deg : b2p12.degree ≤ 6118 := by decide +kernel
private def b2p13 : Plan := ⟨5388399,5394586,35000,1500,395,250,4477444499,60000000⟩
private theorem b2p13_q1 : P64Ticket b2p13 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110359705,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p13_q2 : P64Ticket b2p13 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110359705,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p13_deg : b2p13.degree ≤ 6118 := by decide +kernel
private def b2p14 : Plan := ⟨5394587,5400541,35000,1500,395,250,4475955749,60000000⟩
private theorem b2p14_q1 : P64Ticket b2p14 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110378388,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p14_q2 : P64Ticket b2p14 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110378388,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p14_deg : b2p14.degree ≤ 6118 := by decide +kernel
private def b2p15 : Plan := ⟨5400542,5406276,35000,1500,395,250,4474521999,60000000⟩
private theorem b2p15_q1 : P64Ticket b2p15 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110392400,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p15_q2 : P64Ticket b2p15 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110392400,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p15_deg : b2p15.degree ≤ 6118 := by decide +kernel
private def b2p16 : Plan := ⟨5406277,5411757,35000,1500,395,250,4473151749,60000000⟩
private theorem b2p16_q1 : P64Ticket b2p16 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110406412,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p16_q2 : P64Ticket b2p16 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110406412,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p16_deg : b2p16.degree ≤ 6118 := by decide +kernel
private def b2p17 : Plan := ⟨5411758,5417028,35000,1500,395,250,4471833999,60000000⟩
private theorem b2p17_q1 : P64Ticket b2p17 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110420425,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p17_q2 : P64Ticket b2p17 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110420425,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p17_deg : b2p17.degree ≤ 6118 := by decide +kernel
private def b2p18 : Plan := ⟨5417029,5422094,35000,1500,395,250,4470567499,60000000⟩
private theorem b2p18_q1 : P64Ticket b2p18 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110429766,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p18_q2 : P64Ticket b2p18 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110429766,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p18_deg : b2p18.degree ≤ 6118 := by decide +kernel
private def b2p19 : Plan := ⟨5422095,5426960,35000,1500,395,250,4469350999,60000000⟩
private theorem b2p19_q1 : P64Ticket b2p19 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110443778,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p19_q2 : P64Ticket b2p19 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110443778,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p19_deg : b2p19.degree ≤ 6118 := by decide +kernel
private def b2p20 : Plan := ⟨5426961,5431630,35000,1500,395,250,4468183499,60000000⟩
private theorem b2p20_q1 : P64Ticket b2p20 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110457790,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p20_q2 : P64Ticket b2p20 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110457790,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p20_deg : b2p20.degree ≤ 6118 := by decide +kernel
private def b2p21 : Plan := ⟨5431631,5436097,35000,1500,395,250,4467066749,60000000⟩
private theorem b2p21_q1 : P64Ticket b2p21 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110467132,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p21_q2 : P64Ticket b2p21 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110467132,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p21_deg : b2p21.degree ≤ 6118 := by decide +kernel
private def b2p22 : Plan := ⟨5436098,5440372,35000,1500,395,250,4465997999,60000000⟩
private theorem b2p22_q1 : P64Ticket b2p22 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110481144,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p22_q2 : P64Ticket b2p22 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110481144,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p22_deg : b2p22.degree ≤ 6118 := by decide +kernel
private def b2p23 : Plan := ⟨5440373,5444470,35000,1500,395,250,4464973499,60000000⟩
private theorem b2p23_q1 : P64Ticket b2p23 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110490485,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p23_q2 : P64Ticket b2p23 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110490485,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p23_deg : b2p23.degree ≤ 6118 := by decide +kernel
private def b2p24 : Plan := ⟨5444471,5448405,35000,1500,395,250,4463989749,60000000⟩
private theorem b2p24_q1 : P64Ticket b2p24 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110499827,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p24_q2 : P64Ticket b2p24 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110499827,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p24_deg : b2p24.degree ≤ 6118 := by decide +kernel
private def b2p25 : Plan := ⟨5448406,5452166,35000,1500,395,250,4463049499,60000000⟩
private theorem b2p25_q1 : P64Ticket b2p25 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110509168,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p25_q2 : P64Ticket b2p25 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110509168,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p25_deg : b2p25.degree ≤ 6118 := by decide +kernel
private def b2p26 : Plan := ⟨5452167,5455758,35000,1500,395,250,4462151499,60000000⟩
private theorem b2p26_q1 : P64Ticket b2p26 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110518510,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p26_q2 : P64Ticket b2p26 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110518510,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p26_deg : b2p26.degree ≤ 6118 := by decide +kernel
private def b2p27 : Plan := ⟨5455759,5459184,35000,1500,395,250,4461294999,60000000⟩
private theorem b2p27_q1 : P64Ticket b2p27 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110527851,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p27_q2 : P64Ticket b2p27 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110527851,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p27_deg : b2p27.degree ≤ 6118 := by decide +kernel
private def b2p28 : Plan := ⟨5459185,5462449,35000,1500,395,250,4460478749,60000000⟩
private theorem b2p28_q1 : P64Ticket b2p28 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110537193,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p28_q2 : P64Ticket b2p28 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110537193,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p28_deg : b2p28.degree ≤ 6118 := by decide +kernel
private def b2p29 : Plan := ⟨5462450,5465582,35000,1500,395,250,4459695499,60000000⟩
private theorem b2p29_q1 : P64Ticket b2p29 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110541863,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p29_q2 : P64Ticket b2p29 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110541863,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p29_deg : b2p29.degree ≤ 6118 := by decide +kernel
private def b2p30 : Plan := ⟨5465583,5468589,35000,1500,395,250,4458943749,60000000⟩
private theorem b2p30_q1 : P64Ticket b2p30 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110551205,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p30_q2 : P64Ticket b2p30 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110551205,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p30_deg : b2p30.degree ≤ 6118 := by decide +kernel
private def b2p31 : Plan := ⟨5468590,5471446,35000,1500,395,250,4458229499,60000000⟩
private theorem b2p31_q1 : P64Ticket b2p31 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110560546,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p31_q2 : P64Ticket b2p31 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110560546,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p31_deg : b2p31.degree ≤ 6118 := by decide +kernel
private def b2p32 : Plan := ⟨5471447,5474169,35000,1500,395,250,4457548749,60000000⟩
private theorem b2p32_q1 : P64Ticket b2p32 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110565217,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p32_q2 : P64Ticket b2p32 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110565217,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p32_deg : b2p32.degree ≤ 6118 := by decide +kernel
private def b2p33 : Plan := ⟨5474170,5476790,35000,1500,395,250,4456893499,60000000⟩
private theorem b2p33_q1 : P64Ticket b2p33 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110574558,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p33_q2 : P64Ticket b2p33 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110574558,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p33_deg : b2p33.degree ≤ 6118 := by decide +kernel
private def b2p34 : Plan := ⟨5476791,5479271,35000,1500,395,250,4456273249,60000000⟩
private theorem b2p34_q1 : P64Ticket b2p34 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110579229,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p34_q2 : P64Ticket b2p34 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110579229,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p34_deg : b2p34.degree ≤ 6118 := by decide +kernel
private def b2p35 : Plan := ⟨5479272,5481671,35000,1500,395,250,4455673249,60000000⟩
private theorem b2p35_q1 : P64Ticket b2p35 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110583900,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p35_q2 : P64Ticket b2p35 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110583900,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p35_deg : b2p35.degree ≤ 6118 := by decide +kernel
private def b2p36 : Plan := ⟨5481672,5483936,35000,1500,395,250,4455106999,60000000⟩
private theorem b2p36_q1 : P64Ticket b2p36 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110593241,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p36_q2 : P64Ticket b2p36 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110593241,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p36_deg : b2p36.degree ≤ 6118 := by decide +kernel
private def b2p37 : Plan := ⟨5483937,5486121,35000,1500,395,250,4454560749,60000000⟩
private theorem b2p37_q1 : P64Ticket b2p37 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110597912,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p37_q2 : P64Ticket b2p37 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110597912,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p37_deg : b2p37.degree ≤ 6118 := by decide +kernel
private def b2p38 : Plan := ⟨5486122,5488183,35000,1500,395,250,4454045249,60000000⟩
private theorem b2p38_q1 : P64Ticket b2p38 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110602583,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p38_q2 : P64Ticket b2p38 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110602583,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p38_deg : b2p38.degree ≤ 6118 := by decide +kernel
private def b2p39 : Plan := ⟨5488184,5490178,35000,1500,395,250,4453546499,60000000⟩
private theorem b2p39_q1 : P64Ticket b2p39 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110607253,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p39_q2 : P64Ticket b2p39 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110607253,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p39_deg : b2p39.degree ≤ 6118 := by decide +kernel
private def b2p40 : Plan := ⟨5490179,5492049,35000,1500,395,250,4453078749,60000000⟩
private theorem b2p40_q1 : P64Ticket b2p40 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110611924,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p40_q2 : P64Ticket b2p40 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110611924,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p40_deg : b2p40.degree ≤ 6118 := by decide +kernel
private def b2p41 : Plan := ⟨5492050,5493859,35000,1500,395,250,4452626249,60000000⟩
private theorem b2p41_q1 : P64Ticket b2p41 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110616595,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p41_q2 : P64Ticket b2p41 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110616595,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p41_deg : b2p41.degree ≤ 6118 := by decide +kernel
private def b2p42 : Plan := ⟨5493860,5495549,35000,1500,395,250,4452203749,60000000⟩
private theorem b2p42_q1 : P64Ticket b2p42 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110621265,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p42_q2 : P64Ticket b2p42 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110621265,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p42_deg : b2p42.degree ≤ 6118 := by decide +kernel
private def b2p43 : Plan := ⟨5495550,5497184,35000,1500,395,250,4451794999,60000000⟩
private theorem b2p43_q1 : P64Ticket b2p43 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110625936,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p43_q2 : P64Ticket b2p43 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110625936,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p43_deg : b2p43.degree ≤ 6118 := by decide +kernel
private def b2p44 : Plan := ⟨5497185,5498753,35000,1500,395,250,4451402749,60000000⟩
private theorem b2p44_q1 : P64Ticket b2p44 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110630607,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p44_q2 : P64Ticket b2p44 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110630607,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p44_deg : b2p44.degree ≤ 6118 := by decide +kernel
private def b2p45 : Plan := ⟨5498754,5500222,35000,1500,395,250,4451035499,60000000⟩
private theorem b2p45_q1 : P64Ticket b2p45 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110635278,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p45_q2 : P64Ticket b2p45 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110635278,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p45_deg : b2p45.degree ≤ 6118 := by decide +kernel
private def b2p46 : Plan := ⟨5500223,5501642,35000,1500,395,250,4450680499,60000000⟩
private theorem b2p46_q1 : P64Ticket b2p46 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110635278,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p46_q2 : P64Ticket b2p46 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110635278,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p46_deg : b2p46.degree ≤ 6118 := by decide +kernel
private def b2p47 : Plan := ⟨5501643,5502999,35000,1500,395,250,4450341249,60000000⟩
private theorem b2p47_q1 : P64Ticket b2p47 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110639948,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p47_q2 : P64Ticket b2p47 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110639948,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p47_deg : b2p47.degree ≤ 6118 := by decide +kernel
private def b2p48 : Plan := ⟨5503000,5504266,35000,1500,395,250,4450024499,60000000⟩
private theorem b2p48_q1 : P64Ticket b2p48 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110644619,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p48_q2 : P64Ticket b2p48 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110644619,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p48_deg : b2p48.degree ≤ 6118 := by decide +kernel
private def b2p49 : Plan := ⟨5504267,5505491,35000,1500,395,250,4449718249,60000000⟩
private theorem b2p49_q1 : P64Ticket b2p49 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110649290,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p49_q2 : P64Ticket b2p49 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110649290,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p49_deg : b2p49.degree ≤ 6118 := by decide +kernel
private def b2p50 : Plan := ⟨5505492,5506675,35000,1500,395,250,4449422249,60000000⟩
private theorem b2p50_q1 : P64Ticket b2p50 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110649290,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p50_q2 : P64Ticket b2p50 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110649290,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p50_deg : b2p50.degree ≤ 6118 := by decide +kernel
private def b2p51 : Plan := ⟨5506676,5507768,35000,1500,395,250,4449148999,60000000⟩
private theorem b2p51_q1 : P64Ticket b2p51 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110653960,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p51_q2 : P64Ticket b2p51 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110653960,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p51_deg : b2p51.degree ≤ 6118 := by decide +kernel
private def b2p52 : Plan := ⟨5507769,5508814,35000,1500,395,250,4448887499,60000000⟩
private theorem b2p52_q1 : P64Ticket b2p52 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110653960,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p52_q2 : P64Ticket b2p52 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110653960,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p52_deg : b2p52.degree ≤ 6118 := by decide +kernel
private def b2p53 : Plan := ⟨5508815,5509825,35000,1500,395,250,4448634749,60000000⟩
private theorem b2p53_q1 : P64Ticket b2p53 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110658631,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p53_q2 : P64Ticket b2p53 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110658631,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p53_deg : b2p53.degree ≤ 6118 := by decide +kernel
private def b2p54 : Plan := ⟨5509826,5510803,35000,1500,395,250,4448390249,60000000⟩
private theorem b2p54_q1 : P64Ticket b2p54 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110658631,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p54_q2 : P64Ticket b2p54 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110658631,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p54_deg : b2p54.degree ≤ 6118 := by decide +kernel
private def b2p55 : Plan := ⟨5510804,5511710,35000,1500,395,250,4448163499,60000000⟩
private theorem b2p55_q1 : P64Ticket b2p55 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110663302,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p55_q2 : P64Ticket b2p55 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110663302,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p55_deg : b2p55.degree ≤ 6118 := by decide +kernel
private def b2p56 : Plan := ⟨5511711,5512561,35000,1500,395,250,4447950749,60000000⟩
private theorem b2p56_q1 : P64Ticket b2p56 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110663302,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p56_q2 : P64Ticket b2p56 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110663302,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p56_deg : b2p56.degree ≤ 6118 := by decide +kernel
private def b2p57 : Plan := ⟨5512562,5513384,35000,1500,395,250,4447744999,60000000⟩
private theorem b2p57_q1 : P64Ticket b2p57 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110667973,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p57_q2 : P64Ticket b2p57 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110667973,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p57_deg : b2p57.degree ≤ 6118 := by decide +kernel
private def b2p58 : Plan := ⟨5513385,5514179,35000,1500,395,250,4447546249,60000000⟩
private theorem b2p58_q1 : P64Ticket b2p58 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110667973,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p58_q2 : P64Ticket b2p58 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110667973,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p58_deg : b2p58.degree ≤ 6118 := by decide +kernel
private def b2p59 : Plan := ⟨5514180,5514948,35000,1500,395,250,4447353999,60000000⟩
private theorem b2p59_q1 : P64Ticket b2p59 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110672643,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p59_q2 : P64Ticket b2p59 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110672643,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p59_deg : b2p59.degree ≤ 6118 := by decide +kernel
private def b2p60 : Plan := ⟨5514949,5515667,35000,1500,395,250,4447174249,60000000⟩
private theorem b2p60_q1 : P64Ticket b2p60 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110672643,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p60_q2 : P64Ticket b2p60 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110672643,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p60_deg : b2p60.degree ≤ 6118 := by decide +kernel
private def b2p61 : Plan := ⟨5515668,5516322,35000,1500,395,250,4447010499,60000000⟩
private theorem b2p61_q1 : P64Ticket b2p61 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110677314,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p61_q2 : P64Ticket b2p61 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110677314,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p61_deg : b2p61.degree ≤ 6118 := by decide +kernel
private def b2p62 : Plan := ⟨5516323,5516954,35000,1500,395,250,4446852499,60000000⟩
private theorem b2p62_q1 : P64Ticket b2p62 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110677314,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p62_q2 : P64Ticket b2p62 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110677314,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p62_deg : b2p62.degree ≤ 6118 := by decide +kernel
private def b2p63 : Plan := ⟨5516955,5517565,35000,1500,395,250,4446699749,60000000⟩
private theorem b2p63_q1 : P64Ticket b2p63 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110677314,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p63_q2 : P64Ticket b2p63 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110677314,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p63_deg : b2p63.degree ≤ 6118 := by decide +kernel
private def b2p64 : Plan := ⟨5517566,5518156,35000,1500,395,250,4446551999,60000000⟩
private theorem b2p64_q1 : P64Ticket b2p64 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110681985,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p64_q2 : P64Ticket b2p64 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110681985,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p64_deg : b2p64.degree ≤ 6118 := by decide +kernel
private def b2p65 : Plan := ⟨5518157,5518727,35000,1500,395,250,4446409249,60000000⟩
private theorem b2p65_q1 : P64Ticket b2p65 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110681985,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p65_q2 : P64Ticket b2p65 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110681985,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p65_deg : b2p65.degree ≤ 6118 := by decide +kernel
private def b2p66 : Plan := ⟨5518728,5519279,35000,1500,395,250,4446271249,60000000⟩
private theorem b2p66_q1 : P64Ticket b2p66 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110681985,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p66_q2 : P64Ticket b2p66 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110681985,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p66_deg : b2p66.degree ≤ 6118 := by decide +kernel
private def b2p67 : Plan := ⟨5519280,5519791,35000,1500,395,250,4446143249,60000000⟩
private theorem b2p67_q1 : P64Ticket b2p67 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110681985,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p67_q2 : P64Ticket b2p67 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110681985,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p67_deg : b2p67.degree ≤ 6118 := by decide +kernel
private def b2p68 : Plan := ⟨5519792,5520258,35000,1500,395,250,4446026499,60000000⟩
private theorem b2p68_q1 : P64Ticket b2p68 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110686656,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p68_q2 : P64Ticket b2p68 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110686656,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p68_deg : b2p68.degree ≤ 6118 := by decide +kernel
private def b2p69 : Plan := ⟨5520259,5520693,35000,1500,395,250,4445917749,60000000⟩
private theorem b2p69_q1 : P64Ticket b2p69 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110686656,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p69_q2 : P64Ticket b2p69 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110686656,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p69_deg : b2p69.degree ≤ 6118 := by decide +kernel
private def b2p70 : Plan := ⟨5520694,5521114,35000,1500,395,250,4445812499,60000000⟩
private theorem b2p70_q1 : P64Ticket b2p70 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110686656,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p70_q2 : P64Ticket b2p70 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110686656,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p70_deg : b2p70.degree ≤ 6118 := by decide +kernel
private def b2p71 : Plan := ⟨5521115,5521520,35000,1500,395,250,4445710999,60000000⟩
private theorem b2p71_q1 : P64Ticket b2p71 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110686656,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p71_q2 : P64Ticket b2p71 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110686656,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p71_deg : b2p71.degree ≤ 6118 := by decide +kernel
private def b2p72 : Plan := ⟨5521521,5521913,35000,1500,395,250,4445612749,60000000⟩
private theorem b2p72_q1 : P64Ticket b2p72 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110691326,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p72_q2 : P64Ticket b2p72 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110691326,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p72_deg : b2p72.degree ≤ 6118 := by decide +kernel
private def b2p73 : Plan := ⟨5521914,5522293,35000,1500,395,250,4445517749,60000000⟩
private theorem b2p73_q1 : P64Ticket b2p73 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110691326,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p73_q2 : P64Ticket b2p73 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110691326,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p73_deg : b2p73.degree ≤ 6118 := by decide +kernel
private def b2p74 : Plan := ⟨5522294,5522660,35000,1500,395,250,4445425999,60000000⟩
private theorem b2p74_q1 : P64Ticket b2p74 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110691326,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p74_q2 : P64Ticket b2p74 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110691326,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p74_deg : b2p74.degree ≤ 6118 := by decide +kernel
private def b2p75 : Plan := ⟨5522661,5523015,35000,1500,395,250,4445337249,60000000⟩
private theorem b2p75_q1 : P64Ticket b2p75 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110691326,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p75_q2 : P64Ticket b2p75 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110691326,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p75_deg : b2p75.degree ≤ 6118 := by decide +kernel
private def b2p76 : Plan := ⟨5523016,5523358,35000,1500,395,250,4445251499,60000000⟩
private theorem b2p76_q1 : P64Ticket b2p76 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110691326,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p76_q2 : P64Ticket b2p76 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110691326,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p76_deg : b2p76.degree ≤ 6118 := by decide +kernel
private def b2p77 : Plan := ⟨5523359,5523685,35000,1500,395,250,4445169749,60000000⟩
private theorem b2p77_q1 : P64Ticket b2p77 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p77_q2 : P64Ticket b2p77 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p77_deg : b2p77.degree ≤ 6118 := by decide +kernel
private def b2p78 : Plan := ⟨5523686,5523983,35000,1500,395,250,4445095249,60000000⟩
private theorem b2p78_q1 : P64Ticket b2p78 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p78_q2 : P64Ticket b2p78 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p78_deg : b2p78.degree ≤ 6118 := by decide +kernel
private def b2p79 : Plan := ⟨5523984,5524255,35000,1500,395,250,4445027249,60000000⟩
private theorem b2p79_q1 : P64Ticket b2p79 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p79_q2 : P64Ticket b2p79 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p79_deg : b2p79.degree ≤ 6118 := by decide +kernel
private def b2p80 : Plan := ⟨5524256,5524503,35000,1500,395,250,4444965249,60000000⟩
private theorem b2p80_q1 : P64Ticket b2p80 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p80_q2 : P64Ticket b2p80 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p80_deg : b2p80.degree ≤ 6118 := by decide +kernel
private def b2p81 : Plan := ⟨5524504,5524729,35000,1500,395,250,4444908749,60000000⟩
private theorem b2p81_q1 : P64Ticket b2p81 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p81_q2 : P64Ticket b2p81 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p81_deg : b2p81.degree ≤ 6118 := by decide +kernel
private def b2p82 : Plan := ⟨5524730,5524947,35000,1500,395,250,4444854249,60000000⟩
private theorem b2p82_q1 : P64Ticket b2p82 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p82_q2 : P64Ticket b2p82 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p82_deg : b2p82.degree ≤ 6118 := by decide +kernel
private def b2p83 : Plan := ⟨5524948,5525158,35000,1500,395,250,4444801499,60000000⟩
private theorem b2p83_q1 : P64Ticket b2p83 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p83_q2 : P64Ticket b2p83 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110695997,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p83_deg : b2p83.degree ≤ 6118 := by decide +kernel
private def b2p84 : Plan := ⟨5525159,5525362,35000,1500,395,250,4444750499,60000000⟩
private theorem b2p84_q1 : P64Ticket b2p84 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p84_q2 : P64Ticket b2p84 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p84_deg : b2p84.degree ≤ 6118 := by decide +kernel
private def b2p85 : Plan := ⟨5525363,5525559,35000,1500,395,250,4444701249,60000000⟩
private theorem b2p85_q1 : P64Ticket b2p85 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p85_q2 : P64Ticket b2p85 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p85_deg : b2p85.degree ≤ 6118 := by decide +kernel
private def b2p86 : Plan := ⟨5525560,5525749,35000,1500,395,250,4444653749,60000000⟩
private theorem b2p86_q1 : P64Ticket b2p86 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p86_q2 : P64Ticket b2p86 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p86_deg : b2p86.degree ≤ 6118 := by decide +kernel
private def b2p87 : Plan := ⟨5525750,5525933,35000,1500,395,250,4444607749,60000000⟩
private theorem b2p87_q1 : P64Ticket b2p87 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p87_q2 : P64Ticket b2p87 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p87_deg : b2p87.degree ≤ 6118 := by decide +kernel
private def b2p88 : Plan := ⟨5525934,5526111,35000,1500,395,250,4444563249,60000000⟩
private theorem b2p88_q1 : P64Ticket b2p88 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p88_q2 : P64Ticket b2p88 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p88_deg : b2p88.degree ≤ 6118 := by decide +kernel
private def b2p89 : Plan := ⟨5526112,5526283,35000,1500,395,250,4444520249,60000000⟩
private theorem b2p89_q1 : P64Ticket b2p89 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p89_q2 : P64Ticket b2p89 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p89_deg : b2p89.degree ≤ 6118 := by decide +kernel
private def b2p90 : Plan := ⟨5526284,5526449,35000,1500,395,250,4444478749,60000000⟩
private theorem b2p90_q1 : P64Ticket b2p90 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p90_q2 : P64Ticket b2p90 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p90_deg : b2p90.degree ≤ 6118 := by decide +kernel
private def b2p91 : Plan := ⟨5526450,5526610,35000,1500,395,250,4444438499,60000000⟩
private theorem b2p91_q1 : P64Ticket b2p91 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p91_q2 : P64Ticket b2p91 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p91_deg : b2p91.degree ≤ 6118 := by decide +kernel
private def b2p92 : Plan := ⟨5526611,5526765,35000,1500,395,250,4444399749,60000000⟩
private theorem b2p92_q1 : P64Ticket b2p92 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p92_q2 : P64Ticket b2p92 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p92_deg : b2p92.degree ≤ 6118 := by decide +kernel
private def b2p93 : Plan := ⟨5526766,5526915,35000,1500,395,250,4444362249,60000000⟩
private theorem b2p93_q1 : P64Ticket b2p93 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p93_q2 : P64Ticket b2p93 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p93_deg : b2p93.degree ≤ 6118 := by decide +kernel
private def b2p94 : Plan := ⟨5526916,5527060,35000,1500,395,250,4444325999,60000000⟩
private theorem b2p94_q1 : P64Ticket b2p94 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p94_q2 : P64Ticket b2p94 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110700668,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p94_deg : b2p94.degree ≤ 6118 := by decide +kernel
private def b2p95 : Plan := ⟨5527061,5527200,35000,1500,395,250,4444290999,60000000⟩
private theorem b2p95_q1 : P64Ticket b2p95 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p95_q2 : P64Ticket b2p95 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p95_deg : b2p95.degree ≤ 6118 := by decide +kernel
private def b2p96 : Plan := ⟨5527201,5527335,35000,1500,395,250,4444257249,60000000⟩
private theorem b2p96_q1 : P64Ticket b2p96 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p96_q2 : P64Ticket b2p96 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p96_deg : b2p96.degree ≤ 6118 := by decide +kernel
private def b2p97 : Plan := ⟨5527336,5527466,35000,1500,395,250,4444224499,60000000⟩
private theorem b2p97_q1 : P64Ticket b2p97 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p97_q2 : P64Ticket b2p97 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p97_deg : b2p97.degree ≤ 6118 := by decide +kernel
private def b2p98 : Plan := ⟨5527467,5527593,35000,1500,395,250,4444192749,60000000⟩
private theorem b2p98_q1 : P64Ticket b2p98 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p98_q2 : P64Ticket b2p98 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p98_deg : b2p98.degree ≤ 6118 := by decide +kernel
private def b2p99 : Plan := ⟨5527594,5527715,35000,1500,395,250,4444162249,60000000⟩
private theorem b2p99_q1 : P64Ticket b2p99 1 80000000000000000 42000 ⟨2842055486867076,209141141314554,69713713771518,0⟩ ⟨2842429636035396,208923640999434,69641213666478,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p99_q2 : P64Ticket b2p99 2 160000000000000000 42000 ⟨5684110926365400,418282279143480,139427426381160,0⟩ ⟨5684859224702040,417847278513240,139282426171080,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p99_deg : b2p99.degree ≤ 6118 := by decide +kernel
private def b2p100 : Plan := ⟨5527716,5527883,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p100_q1 : P64Ticket b2p100 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p100_q2 : P64Ticket b2p100 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p100_deg : b2p100.degree ≤ 6118 := by decide +kernel
private def b2p101 : Plan := ⟨5527884,5528126,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p101_q1 : P64Ticket b2p101 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p101_q2 : P64Ticket b2p101 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,110705338,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p101_deg : b2p101.degree ≤ 6118 := by decide +kernel
private def b2p102 : Plan := ⟨5528127,5528476,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p102_q1 : P64Ticket b2p102 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,110710009,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p102_q2 : P64Ticket b2p102 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,110710009,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p102_deg : b2p102.degree ≤ 6118 := by decide +kernel
private def b2p103 : Plan := ⟨5528477,5528981,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p103_q1 : P64Ticket b2p103 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,110714680,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p103_q2 : P64Ticket b2p103 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,110714680,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p103_deg : b2p103.degree ≤ 6118 := by decide +kernel
private def b2p104 : Plan := ⟨5528982,5529710,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p104_q1 : P64Ticket b2p104 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,110719351,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p104_q2 : P64Ticket b2p104 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,110719351,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p104_deg : b2p104.degree ≤ 6118 := by decide +kernel
private def b2p105 : Plan := ⟨5529711,5530761,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p105_q1 : P64Ticket b2p105 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,110724021,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p105_q2 : P64Ticket b2p105 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,110724021,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p105_deg : b2p105.degree ≤ 6118 := by decide +kernel
private def b2p106 : Plan := ⟨5530762,5532277,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p106_q1 : P64Ticket b2p106 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,110738033,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p106_q2 : P64Ticket b2p106 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,110738033,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p106_deg : b2p106.degree ≤ 6118 := by decide +kernel
private def b2p107 : Plan := ⟨5532278,5534464,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p107_q1 : P64Ticket b2p107 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,110752046,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p107_q2 : P64Ticket b2p107 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,110752046,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p107_deg : b2p107.degree ≤ 6118 := by decide +kernel
private def b2p108 : Plan := ⟨5534465,5537619,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p108_q1 : P64Ticket b2p108 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,110775399,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p108_q2 : P64Ticket b2p108 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,110775399,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p108_deg : b2p108.degree ≤ 6118 := by decide +kernel
private def b2p109 : Plan := ⟨5537620,5542170,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p109_q1 : P64Ticket b2p109 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,110808094,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p109_q2 : P64Ticket b2p109 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,110808094,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p109_deg : b2p109.degree ≤ 6118 := by decide +kernel
private def b2p110 : Plan := ⟨5542171,5548734,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p110_q1 : P64Ticket b2p110 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,110854801,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p110_q2 : P64Ticket b2p110 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,110854801,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p110_deg : b2p110.degree ≤ 6118 := by decide +kernel
private def b2p111 : Plan := ⟨5548735,5558200,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p111_q1 : P64Ticket b2p111 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,110920191,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p111_q2 : P64Ticket b2p111 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,110920191,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p111_deg : b2p111.degree ≤ 6118 := by decide +kernel
private def b2p112 : Plan := ⟨5558201,5571852,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p112_q1 : P64Ticket b2p112 1 80000000000000000 42000 ⟨2842055486867076,1192403730403044,397467910134348,0⟩ ⟨2842429636035396,1192402935446004,397467645148668,0⟩ ⟨true,78,111013606,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p112_q2 : P64Ticket b2p112 2 160000000000000000 42000 ⟨5684110926365400,2384807440932162,794935813644054,0⟩ ⟨5684859224702040,2384805851018082,794935283672694,0⟩ ⟨true,78,111013606,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p112_deg : b2p112.degree ≤ 6118 := by decide +kernel
private def b2p113 : Plan := ⟨5571853,5872020,35000,1500,395,0,4444157999,60000000⟩
private theorem b2p113_q1 : P64Ticket b2p113 1 80000000000000000 42000 ⟨2842055486867076,0,0,794935820268696⟩ ⟨2842429636035396,0,0,794935290297336⟩ ⟨true,78,113129441,3592,1853,430958,996145449,3797468355,0,0⟩ := by decide +kernel
private theorem b2p113_q2 : P64Ticket b2p113 2 160000000000000000 42000 ⟨5684110926365400,0,0,1589871627288108⟩ ⟨5684859224702040,0,0,1589870567345388⟩ ⟨true,78,113129441,3592,1853,430958,996145449,7594936710,0,0⟩ := by decide +kernel
private theorem b2p113_deg : b2p113.degree ≤ 6118 := by decide +kernel
private def b2h0 : Plan := ⟨5242874,5274256,42000,900,240,180,2713380479,3285959⟩
private theorem b2h0_q1 : Ticket b2h0 1 119000000000000000 ⟨56290730445144,140943356676,46981118892,0⟩ ⟨56372267790264,82944310356,27648103452,0⟩ := by decide +kernel
private theorem b2h0_q2 : Ticket b2h0 2 238000000000000000 ⟨112581443754996,281886671214,93962223738,0⟩ ⟨112744518445236,165888578574,55296192858,0⟩ := by decide +kernel
private def b2h1 : Plan := ⟨5274257,5303124,42000,900,240,180,2708184239,3284106⟩
private theorem b2h1_q1 : Ticket b2h1 1 119000000000000000 ⟨56258978749068,140865274962,46955091654,0⟩ ⟨56340516094188,82866228642,27622076214,0⟩ := by decide +kernel
private theorem b2h1_q2 : Ticket b2h1 2 238000000000000000 ⟨112517940362844,281730507786,93910169262,0⟩ ⟨112681015053084,165732415146,55244138382,0⟩ := by decide +kernel
private def b2h2 : Plan := ⟨5303125,5329624,42000,900,240,180,2703414239,3282254⟩
private theorem b2h2_q1 : Ticket b2h2 1 119000000000000000 ⟨56227244188284,140787235386,46929078462,0⟩ ⟨56308781533404,82788189066,27596063022,0⟩ := by decide +kernel
private theorem b2h2_q2 : Ticket b2h2 2 238000000000000000 ⟨112454471241276,281574428634,93858142878,0⟩ ⟨112617545931516,165576335994,55192111998,0⟩ := by decide +kernel
private def b2h3 : Plan := ⟨5329625,5353867,42000,900,240,180,2699050499,3281329⟩
private theorem b2h3_q1 : Ticket b2h3 1 119000000000000000 ⟨56211394043184,140748257736,46916085912,0⟩ ⟨56292931388304,82749211416,27583070472,0⟩ := by decide +kernel
private theorem b2h3_q2 : Ticket b2h3 2 238000000000000000 ⟨112422770951076,281496473334,93832157778,0⟩ ⟨112585845641316,165498380694,55166126898,0⟩ := by decide +kernel
private def b2h4 : Plan := ⟨5353868,5376036,42000,900,240,180,2695060079,3280404⟩
private theorem b2h4_q1 : Ticket b2h4 1 119000000000000000 ⟨56195543898084,140709280086,46903093362,0⟩ ⟨56277081243204,82710233766,27570077922,0⟩ := by decide +kernel
private theorem b2h4_q2 : Ticket b2h4 2 238000000000000000 ⟨112391070660876,281418518034,93806172678,0⟩ ⟨112554145351116,165420425394,55140141798,0⟩ := by decide +kernel
private def b2h5 : Plan := ⟨5376037,5396225,42000,900,240,180,2691426059,3279480⟩
private theorem b2h5_q1 : Ticket b2h5 1 119000000000000000 ⟨56179710888276,140670344574,46890114858,0⟩ ⟨56261248233396,82671298254,27557099418,0⟩ := by decide +kernel
private theorem b2h5_q2 : Ticket b2h5 2 238000000000000000 ⟨112359404641260,281340647010,93780215670,0⟩ ⟨112522479331500,165342554370,55114184790,0⟩ := by decide +kernel
private def b2h6 : Plan := ⟨5396226,5414607,42000,900,240,180,2688117299,3278557⟩
private theorem b2h6_q1 : Ticket b2h6 1 119000000000000000 ⟨56163895013760,140631451200,46877150400,0⟩ ⟨56245432358880,82632404880,27544134960,0⟩ := by decide +kernel
private theorem b2h6_q2 : Ticket b2h6 2 238000000000000000 ⟨112327772892228,281262860262,93754286754,0⟩ ⟨112490847582468,165264767622,55088255874,0⟩ := by decide +kernel
private def b2h7 : Plan := ⟨5414608,5431301,42000,900,240,180,2685112379,3277634⟩
private theorem b2h7_q1 : Ticket b2h7 1 119000000000000000 ⟨56148079139244,140592557826,46864185942,0⟩ ⟨56229616484364,82593511506,27531170502,0⟩ := by decide +kernel
private theorem b2h7_q2 : Ticket b2h7 2 238000000000000000 ⟨112296141143196,281185073514,93728357838,0⟩ ⟨112459215833436,165186980874,55062326958,0⟩ := by decide +kernel
private def b2h8 : Plan := ⟨5431302,5446466,42000,900,240,180,2682382679,3276711⟩
private theorem b2h8_q1 : Ticket b2h8 1 119000000000000000 ⟨56132263264728,140553664452,46851221484,0⟩ ⟨56213800609848,82554618132,27518206044,0⟩ := by decide +kernel
private theorem b2h8_q2 : Ticket b2h8 2 238000000000000000 ⟨112264509394164,281107286766,93702428922,0⟩ ⟨112427584084404,165109194126,55036398042,0⟩ := by decide +kernel
private def b2h9 : Plan := ⟨5446467,5460182,42000,900,240,180,2679913799,3275789⟩
private theorem b2h9_q1 : Ticket b2h9 1 119000000000000000 ⟨56116464525504,140514813216,46838271072,0⟩ ⟨56198001870624,82515766896,27505255632,0⟩ := by decide +kernel
private theorem b2h9_q2 : Ticket b2h9 2 238000000000000000 ⟨112232911915716,281029584294,93676528098,0⟩ ⟨112395986605956,165031491654,55010497218,0⟩ := by decide +kernel
private def b2h10 : Plan := ⟨5460183,5472605,42000,900,240,180,2677677659,3274868⟩
private theorem b2h10_q1 : Ticket b2h10 1 119000000000000000 ⟨56100682921572,140476004118,46825334706,0⟩ ⟨56182220266692,82476957798,27492319266,0⟩ := by decide +kernel
private theorem b2h10_q2 : Ticket b2h10 2 238000000000000000 ⟨112201348707852,280951966098,93650655366,0⟩ ⟨112364423398092,164953873458,54984624486,0⟩ := by decide +kernel
private def b2h11 : Plan := ⟨5472606,5483828,42000,900,240,180,2675657519,3274868⟩
private theorem b2h11_q1 : Ticket b2h11 1 119000000000000000 ⟨56100682921572,140476004118,46825334706,0⟩ ⟨56182220266692,82476957798,27492319266,0⟩ := by decide +kernel
private theorem b2h11_q2 : Ticket b2h11 2 238000000000000000 ⟨112201348707852,280951966098,93650655366,0⟩ ⟨112364423398092,164953873458,54984624486,0⟩ := by decide +kernel
private def b2h12 : Plan := ⟨5483829,5493939,42000,900,240,180,2673837539,3273947⟩
private theorem b2h12_q1 : Ticket b2h12 1 119000000000000000 ⟨56084901317640,140437195020,46812398340,0⟩ ⟨56166438662760,82438148700,27479382900,0⟩ := by decide +kernel
private theorem b2h12_q2 : Ticket b2h12 2 238000000000000000 ⟨112169785499988,280874347902,93624782634,0⟩ ⟨112332860190228,164876255262,54958751754,0⟩ := by decide +kernel
private def b2h13 : Plan := ⟨5493940,5503115,42000,900,240,180,2672185859,3273947⟩
private theorem b2h13_q1 : Ticket b2h13 1 119000000000000000 ⟨56084901317640,140437195020,46812398340,0⟩ ⟨56166438662760,82438148700,27479382900,0⟩ := by decide +kernel
private theorem b2h13_q2 : Ticket b2h13 2 238000000000000000 ⟨112169785499988,280874347902,93624782634,0⟩ ⟨112332860190228,164876255262,54958751754,0⟩ := by decide +kernel
private def b2h14 : Plan := ⟨5503116,5511330,42000,900,240,180,2670707159,3273027⟩
private theorem b2h14_q1 : Ticket b2h14 1 119000000000000000 ⟨56069136849000,140398428060,46799476020,0⟩ ⟨56150674194120,82399381740,27466460580,0⟩ := by decide +kernel
private theorem b2h14_q2 : Ticket b2h14 2 238000000000000000 ⟨112138256562708,280796813982,93598937994,0⟩ ⟨112301331252948,164798721342,54932907114,0⟩ := by decide +kernel
private def b2h15 : Plan := ⟨5511331,5518757,42000,900,240,180,2669370299,3273027⟩
private theorem b2h15_q1 : Ticket b2h15 1 119000000000000000 ⟨56069136849000,140398428060,46799476020,0⟩ ⟨56150674194120,82399381740,27466460580,0⟩ := by decide +kernel
private theorem b2h15_q2 : Ticket b2h15 2 238000000000000000 ⟨112138256562708,280796813982,93598937994,0⟩ ⟨112301331252948,164798721342,54932907114,0⟩ := by decide +kernel
private def b2h16 : Plan := ⟨5518758,5525458,42000,900,240,180,2668164119,3272107⟩
private theorem b2h16_q1 : Ticket b2h16 1 119000000000000000 ⟨56053372380360,140359661100,46786553700,0⟩ ⟨56134909725480,82360614780,27453538260,0⟩ := by decide +kernel
private theorem b2h16_q2 : Ticket b2h16 2 238000000000000000 ⟨112106727625428,280719280062,93573093354,0⟩ ⟨112269802315668,164721187422,54907062474,0⟩ := by decide +kernel
private def b2h17 : Plan := ⟨5525459,5531491,42000,900,240,180,2667078179,3272107⟩
private theorem b2h17_q1 : Ticket b2h17 1 119000000000000000 ⟨56053372380360,140359661100,46786553700,0⟩ ⟨56134909725480,82360614780,27453538260,0⟩ := by decide +kernel
private theorem b2h17_q2 : Ticket b2h17 2 238000000000000000 ⟨112106727625428,280719280062,93573093354,0⟩ ⟨112269802315668,164721187422,54907062474,0⟩ := by decide +kernel
private def b2h18 : Plan := ⟨5531492,5537920,42000,1100,290,0,3259049199,2681460⟩
private theorem b2h18_q1 : Ticket b2h18 1 119000000000000000 ⟨68298801587136,28649759489604,9549919829868,0⟩ ⟨68446330268256,28649331926964,9549777308988,0⟩ := by decide +kernel
private theorem b2h18_q2 : Ticket b2h18 2 238000000000000000 ⟨136597577693280,57299508290142,19099836096714,0⟩ ⟨136892635055520,57298653164862,19099551054954,0⟩ := by decide +kernel
private def b2h19 : Plan := ⟨5537921,5547190,42000,1100,290,0,3259049199,2679603⟩
private theorem b2h19_q1 : Ticket b2h19 1 119000000000000000 ⟨68251483384992,28629909894042,9543303298014,0⟩ ⟨68399012066112,28629482331402,9543160777134,0⟩ := by decide +kernel
private theorem b2h19_q2 : Ticket b2h19 2 238000000000000000 ⟨136502941288992,57259809099018,19086603033006,0⟩ ⟨136797998651232,57258953973738,19086317991246,0⟩ := by decide +kernel
private def b2h20 : Plan := ⟨5547191,5560558,42000,1100,290,0,3259049199,2677749⟩
private theorem b2h20_q1 : Ticket b2h20 1 119000000000000000 ⟨68204241625824,28610092365678,9536697455226,0⟩ ⟨68351770306944,28609664803038,9536554934346,0⟩ := by decide +kernel
private theorem b2h20_q2 : Ticket b2h20 2 238000000000000000 ⟨136408457770656,57220174042290,19073391347430,0⟩ ⟨136703515132896,57219318917010,19073106305670,0⟩ := by decide +kernel
private def b2h21 : Plan := ⟨5560559,5579834,42000,1100,290,0,3259049199,2674048⟩
private theorem b2h21_q1 : Ticket b2h21 1 119000000000000000 ⟨68109936474432,28570532132412,9523510710804,0⟩ ⟨68257465155552,28570104569772,9523368189924,0⟩ := by decide +kernel
private theorem b2h21_q2 : Ticket b2h21 2 238000000000000000 ⟨136219847467872,57141053575758,19047017858586,0⟩ ⟨136514904830112,57140198450478,19046732816826,0⟩ := by decide +kernel
private def b2h22 : Plan := ⟨5579835,5872020,42000,1100,290,0,3259049199,2625070⟩
private theorem b2h22_q1 : Ticket b2h22 1 119000000000000000 ⟨66861928448256,0,0,18698002038576⟩ ⟨67009457129376,0,0,18697716996816⟩ := by decide +kernel
private theorem b2h22_q2 : Ticket b2h22 2 238000000000000000 ⟨133723831415520,0,0,37395996951108⟩ ⟨134018888777760,0,0,37395426867588⟩ := by decide +kernel

private theorem band2MidLabels {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F ≤ 40 * q)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 25000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, 1481386 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z ∈ S, ∀ i, f.k i = 3 → i ∈ Az z)
    (gap : ∀ z ∈ S, 35000 ≤ G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z) ≤ 42000) :
    S.card ≤ 80000000000000000 * q := by
  by_cases h_5512561 : f.WF ≤ 5512561
  ·
    by_cases h_5459184 : f.WF ≤ 5459184
    ·
      by_cases h_5394586 : f.WF ≤ 5394586
      ·
        by_cases h_5341649 : f.WF ≤ 5341649
        ·
          by_cases h_5292829 : f.WF ≤ 5292829
          ·
            by_cases h_5260992 : f.WF ≤ 5260992
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p0 80000000000000000 42000 _ _ _ b2p0_q1 f seed (by change 5242874 ≤ f.WF; omega) (by change f.WF ≤ 5260992; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p0 160000000000000000 42000 _ _ _ b2p0_q2 f seed (by change 5242874 ≤ f.WF; omega) (by change f.WF ≤ 5260992; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5277609 : f.WF ≤ 5277609
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p1 80000000000000000 42000 _ _ _ b2p1_q1 f seed (by change 5260993 ≤ f.WF; omega) (by change f.WF ≤ 5277609; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p1 160000000000000000 42000 _ _ _ b2p1_q2 f seed (by change 5260993 ≤ f.WF; omega) (by change f.WF ≤ 5277609; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p2 80000000000000000 42000 _ _ _ b2p2_q1 f seed (by change 5277610 ≤ f.WF; omega) (by change f.WF ≤ 5292829; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p2 160000000000000000 42000 _ _ _ b2p2_q2 f seed (by change 5277610 ≤ f.WF; omega) (by change f.WF ≤ 5292829; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5319457 : f.WF ≤ 5319457
            ·
              by_cases h_5306748 : f.WF ≤ 5306748
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p3 80000000000000000 42000 _ _ _ b2p3_q1 f seed (by change 5292830 ≤ f.WF; omega) (by change f.WF ≤ 5306748; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p3 160000000000000000 42000 _ _ _ b2p3_q2 f seed (by change 5292830 ≤ f.WF; omega) (by change f.WF ≤ 5306748; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p4 80000000000000000 42000 _ _ _ b2p4_q1 f seed (by change 5306749 ≤ f.WF; omega) (by change f.WF ≤ 5319457; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p4 160000000000000000 42000 _ _ _ b2p4_q2 f seed (by change 5306749 ≤ f.WF; omega) (by change f.WF ≤ 5319457; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5331063 : f.WF ≤ 5331063
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p5 80000000000000000 42000 _ _ _ b2p5_q1 f seed (by change 5319458 ≤ f.WF; omega) (by change f.WF ≤ 5331063; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p5 160000000000000000 42000 _ _ _ b2p5_q2 f seed (by change 5319458 ≤ f.WF; omega) (by change f.WF ≤ 5331063; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p6 80000000000000000 42000 _ _ _ b2p6_q1 f seed (by change 5331064 ≤ f.WF; omega) (by change f.WF ≤ 5341649; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p6 160000000000000000 42000 _ _ _ b2p6_q2 f seed (by change 5331064 ≤ f.WF; omega) (by change f.WF ≤ 5341649; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5368024 : f.WF ≤ 5368024
          ·
            by_cases h_5351291 : f.WF ≤ 5351291
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p7 80000000000000000 42000 _ _ _ b2p7_q1 f seed (by change 5341650 ≤ f.WF; omega) (by change f.WF ≤ 5351291; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p7 160000000000000000 42000 _ _ _ b2p7_q2 f seed (by change 5341650 ≤ f.WF; omega) (by change f.WF ≤ 5351291; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5360061 : f.WF ≤ 5360061
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p8 80000000000000000 42000 _ _ _ b2p8_q1 f seed (by change 5351292 ≤ f.WF; omega) (by change f.WF ≤ 5360061; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p8 160000000000000000 42000 _ _ _ b2p8_q2 f seed (by change 5351292 ≤ f.WF; omega) (by change f.WF ≤ 5360061; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p9 80000000000000000 42000 _ _ _ b2p9_q1 f seed (by change 5360062 ≤ f.WF; omega) (by change f.WF ≤ 5368024; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p9 160000000000000000 42000 _ _ _ b2p9_q2 f seed (by change 5360062 ≤ f.WF; omega) (by change f.WF ≤ 5368024; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5381952 : f.WF ≤ 5381952
            ·
              by_cases h_5375261 : f.WF ≤ 5375261
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p10 80000000000000000 42000 _ _ _ b2p10_q1 f seed (by change 5368025 ≤ f.WF; omega) (by change f.WF ≤ 5375261; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p10 160000000000000000 42000 _ _ _ b2p10_q2 f seed (by change 5368025 ≤ f.WF; omega) (by change f.WF ≤ 5375261; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p11 80000000000000000 42000 _ _ _ b2p11_q1 f seed (by change 5375262 ≤ f.WF; omega) (by change f.WF ≤ 5381952; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p11 160000000000000000 42000 _ _ _ b2p11_q2 f seed (by change 5375262 ≤ f.WF; omega) (by change f.WF ≤ 5381952; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5388398 : f.WF ≤ 5388398
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p12 80000000000000000 42000 _ _ _ b2p12_q1 f seed (by change 5381953 ≤ f.WF; omega) (by change f.WF ≤ 5388398; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p12 160000000000000000 42000 _ _ _ b2p12_q2 f seed (by change 5381953 ≤ f.WF; omega) (by change f.WF ≤ 5388398; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p13 80000000000000000 42000 _ _ _ b2p13_q1 f seed (by change 5388399 ≤ f.WF; omega) (by change f.WF ≤ 5394586; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p13 160000000000000000 42000 _ _ _ b2p13_q2 f seed (by change 5388399 ≤ f.WF; omega) (by change f.WF ≤ 5394586; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5431630 : f.WF ≤ 5431630
        ·
          by_cases h_5411757 : f.WF ≤ 5411757
          ·
            by_cases h_5400541 : f.WF ≤ 5400541
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p14 80000000000000000 42000 _ _ _ b2p14_q1 f seed (by change 5394587 ≤ f.WF; omega) (by change f.WF ≤ 5400541; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p14 160000000000000000 42000 _ _ _ b2p14_q2 f seed (by change 5394587 ≤ f.WF; omega) (by change f.WF ≤ 5400541; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5406276 : f.WF ≤ 5406276
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p15 80000000000000000 42000 _ _ _ b2p15_q1 f seed (by change 5400542 ≤ f.WF; omega) (by change f.WF ≤ 5406276; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p15 160000000000000000 42000 _ _ _ b2p15_q2 f seed (by change 5400542 ≤ f.WF; omega) (by change f.WF ≤ 5406276; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p16 80000000000000000 42000 _ _ _ b2p16_q1 f seed (by change 5406277 ≤ f.WF; omega) (by change f.WF ≤ 5411757; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p16 160000000000000000 42000 _ _ _ b2p16_q2 f seed (by change 5406277 ≤ f.WF; omega) (by change f.WF ≤ 5411757; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5422094 : f.WF ≤ 5422094
            ·
              by_cases h_5417028 : f.WF ≤ 5417028
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p17 80000000000000000 42000 _ _ _ b2p17_q1 f seed (by change 5411758 ≤ f.WF; omega) (by change f.WF ≤ 5417028; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p17 160000000000000000 42000 _ _ _ b2p17_q2 f seed (by change 5411758 ≤ f.WF; omega) (by change f.WF ≤ 5417028; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p18 80000000000000000 42000 _ _ _ b2p18_q1 f seed (by change 5417029 ≤ f.WF; omega) (by change f.WF ≤ 5422094; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p18 160000000000000000 42000 _ _ _ b2p18_q2 f seed (by change 5417029 ≤ f.WF; omega) (by change f.WF ≤ 5422094; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5426960 : f.WF ≤ 5426960
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p19 80000000000000000 42000 _ _ _ b2p19_q1 f seed (by change 5422095 ≤ f.WF; omega) (by change f.WF ≤ 5426960; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p19 160000000000000000 42000 _ _ _ b2p19_q2 f seed (by change 5422095 ≤ f.WF; omega) (by change f.WF ≤ 5426960; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p20 80000000000000000 42000 _ _ _ b2p20_q1 f seed (by change 5426961 ≤ f.WF; omega) (by change f.WF ≤ 5431630; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p20 160000000000000000 42000 _ _ _ b2p20_q2 f seed (by change 5426961 ≤ f.WF; omega) (by change f.WF ≤ 5431630; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5444470 : f.WF ≤ 5444470
          ·
            by_cases h_5436097 : f.WF ≤ 5436097
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p21 80000000000000000 42000 _ _ _ b2p21_q1 f seed (by change 5431631 ≤ f.WF; omega) (by change f.WF ≤ 5436097; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p21 160000000000000000 42000 _ _ _ b2p21_q2 f seed (by change 5431631 ≤ f.WF; omega) (by change f.WF ≤ 5436097; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5440372 : f.WF ≤ 5440372
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p22 80000000000000000 42000 _ _ _ b2p22_q1 f seed (by change 5436098 ≤ f.WF; omega) (by change f.WF ≤ 5440372; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p22 160000000000000000 42000 _ _ _ b2p22_q2 f seed (by change 5436098 ≤ f.WF; omega) (by change f.WF ≤ 5440372; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p23 80000000000000000 42000 _ _ _ b2p23_q1 f seed (by change 5440373 ≤ f.WF; omega) (by change f.WF ≤ 5444470; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p23 160000000000000000 42000 _ _ _ b2p23_q2 f seed (by change 5440373 ≤ f.WF; omega) (by change f.WF ≤ 5444470; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5452166 : f.WF ≤ 5452166
            ·
              by_cases h_5448405 : f.WF ≤ 5448405
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p24 80000000000000000 42000 _ _ _ b2p24_q1 f seed (by change 5444471 ≤ f.WF; omega) (by change f.WF ≤ 5448405; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p24 160000000000000000 42000 _ _ _ b2p24_q2 f seed (by change 5444471 ≤ f.WF; omega) (by change f.WF ≤ 5448405; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p25 80000000000000000 42000 _ _ _ b2p25_q1 f seed (by change 5448406 ≤ f.WF; omega) (by change f.WF ≤ 5452166; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p25 160000000000000000 42000 _ _ _ b2p25_q2 f seed (by change 5448406 ≤ f.WF; omega) (by change f.WF ≤ 5452166; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5455758 : f.WF ≤ 5455758
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p26 80000000000000000 42000 _ _ _ b2p26_q1 f seed (by change 5452167 ≤ f.WF; omega) (by change f.WF ≤ 5455758; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p26 160000000000000000 42000 _ _ _ b2p26_q2 f seed (by change 5452167 ≤ f.WF; omega) (by change f.WF ≤ 5455758; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p27 80000000000000000 42000 _ _ _ b2p27_q1 f seed (by change 5455759 ≤ f.WF; omega) (by change f.WF ≤ 5459184; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p27 160000000000000000 42000 _ _ _ b2p27_q2 f seed (by change 5455759 ≤ f.WF; omega) (by change f.WF ≤ 5459184; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5493859 : f.WF ≤ 5493859
      ·
        by_cases h_5479271 : f.WF ≤ 5479271
        ·
          by_cases h_5468589 : f.WF ≤ 5468589
          ·
            by_cases h_5462449 : f.WF ≤ 5462449
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p28 80000000000000000 42000 _ _ _ b2p28_q1 f seed (by change 5459185 ≤ f.WF; omega) (by change f.WF ≤ 5462449; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p28 160000000000000000 42000 _ _ _ b2p28_q2 f seed (by change 5459185 ≤ f.WF; omega) (by change f.WF ≤ 5462449; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5465582 : f.WF ≤ 5465582
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p29 80000000000000000 42000 _ _ _ b2p29_q1 f seed (by change 5462450 ≤ f.WF; omega) (by change f.WF ≤ 5465582; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p29 160000000000000000 42000 _ _ _ b2p29_q2 f seed (by change 5462450 ≤ f.WF; omega) (by change f.WF ≤ 5465582; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p30 80000000000000000 42000 _ _ _ b2p30_q1 f seed (by change 5465583 ≤ f.WF; omega) (by change f.WF ≤ 5468589; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p30 160000000000000000 42000 _ _ _ b2p30_q2 f seed (by change 5465583 ≤ f.WF; omega) (by change f.WF ≤ 5468589; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5474169 : f.WF ≤ 5474169
            ·
              by_cases h_5471446 : f.WF ≤ 5471446
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p31 80000000000000000 42000 _ _ _ b2p31_q1 f seed (by change 5468590 ≤ f.WF; omega) (by change f.WF ≤ 5471446; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p31 160000000000000000 42000 _ _ _ b2p31_q2 f seed (by change 5468590 ≤ f.WF; omega) (by change f.WF ≤ 5471446; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p32 80000000000000000 42000 _ _ _ b2p32_q1 f seed (by change 5471447 ≤ f.WF; omega) (by change f.WF ≤ 5474169; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p32 160000000000000000 42000 _ _ _ b2p32_q2 f seed (by change 5471447 ≤ f.WF; omega) (by change f.WF ≤ 5474169; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5476790 : f.WF ≤ 5476790
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p33 80000000000000000 42000 _ _ _ b2p33_q1 f seed (by change 5474170 ≤ f.WF; omega) (by change f.WF ≤ 5476790; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p33 160000000000000000 42000 _ _ _ b2p33_q2 f seed (by change 5474170 ≤ f.WF; omega) (by change f.WF ≤ 5476790; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p34 80000000000000000 42000 _ _ _ b2p34_q1 f seed (by change 5476791 ≤ f.WF; omega) (by change f.WF ≤ 5479271; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p34 160000000000000000 42000 _ _ _ b2p34_q2 f seed (by change 5476791 ≤ f.WF; omega) (by change f.WF ≤ 5479271; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5486121 : f.WF ≤ 5486121
          ·
            by_cases h_5481671 : f.WF ≤ 5481671
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p35 80000000000000000 42000 _ _ _ b2p35_q1 f seed (by change 5479272 ≤ f.WF; omega) (by change f.WF ≤ 5481671; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p35 160000000000000000 42000 _ _ _ b2p35_q2 f seed (by change 5479272 ≤ f.WF; omega) (by change f.WF ≤ 5481671; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5483936 : f.WF ≤ 5483936
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p36 80000000000000000 42000 _ _ _ b2p36_q1 f seed (by change 5481672 ≤ f.WF; omega) (by change f.WF ≤ 5483936; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p36 160000000000000000 42000 _ _ _ b2p36_q2 f seed (by change 5481672 ≤ f.WF; omega) (by change f.WF ≤ 5483936; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p37 80000000000000000 42000 _ _ _ b2p37_q1 f seed (by change 5483937 ≤ f.WF; omega) (by change f.WF ≤ 5486121; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p37 160000000000000000 42000 _ _ _ b2p37_q2 f seed (by change 5483937 ≤ f.WF; omega) (by change f.WF ≤ 5486121; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5490178 : f.WF ≤ 5490178
            ·
              by_cases h_5488183 : f.WF ≤ 5488183
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p38 80000000000000000 42000 _ _ _ b2p38_q1 f seed (by change 5486122 ≤ f.WF; omega) (by change f.WF ≤ 5488183; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p38 160000000000000000 42000 _ _ _ b2p38_q2 f seed (by change 5486122 ≤ f.WF; omega) (by change f.WF ≤ 5488183; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p39 80000000000000000 42000 _ _ _ b2p39_q1 f seed (by change 5488184 ≤ f.WF; omega) (by change f.WF ≤ 5490178; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p39 160000000000000000 42000 _ _ _ b2p39_q2 f seed (by change 5488184 ≤ f.WF; omega) (by change f.WF ≤ 5490178; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5492049 : f.WF ≤ 5492049
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p40 80000000000000000 42000 _ _ _ b2p40_q1 f seed (by change 5490179 ≤ f.WF; omega) (by change f.WF ≤ 5492049; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p40 160000000000000000 42000 _ _ _ b2p40_q2 f seed (by change 5490179 ≤ f.WF; omega) (by change f.WF ≤ 5492049; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p41 80000000000000000 42000 _ _ _ b2p41_q1 f seed (by change 5492050 ≤ f.WF; omega) (by change f.WF ≤ 5493859; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p41 160000000000000000 42000 _ _ _ b2p41_q2 f seed (by change 5492050 ≤ f.WF; omega) (by change f.WF ≤ 5493859; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5504266 : f.WF ≤ 5504266
        ·
          by_cases h_5498753 : f.WF ≤ 5498753
          ·
            by_cases h_5495549 : f.WF ≤ 5495549
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p42 80000000000000000 42000 _ _ _ b2p42_q1 f seed (by change 5493860 ≤ f.WF; omega) (by change f.WF ≤ 5495549; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p42 160000000000000000 42000 _ _ _ b2p42_q2 f seed (by change 5493860 ≤ f.WF; omega) (by change f.WF ≤ 5495549; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5497184 : f.WF ≤ 5497184
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p43 80000000000000000 42000 _ _ _ b2p43_q1 f seed (by change 5495550 ≤ f.WF; omega) (by change f.WF ≤ 5497184; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p43 160000000000000000 42000 _ _ _ b2p43_q2 f seed (by change 5495550 ≤ f.WF; omega) (by change f.WF ≤ 5497184; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p44 80000000000000000 42000 _ _ _ b2p44_q1 f seed (by change 5497185 ≤ f.WF; omega) (by change f.WF ≤ 5498753; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p44 160000000000000000 42000 _ _ _ b2p44_q2 f seed (by change 5497185 ≤ f.WF; omega) (by change f.WF ≤ 5498753; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5501642 : f.WF ≤ 5501642
            ·
              by_cases h_5500222 : f.WF ≤ 5500222
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p45 80000000000000000 42000 _ _ _ b2p45_q1 f seed (by change 5498754 ≤ f.WF; omega) (by change f.WF ≤ 5500222; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p45 160000000000000000 42000 _ _ _ b2p45_q2 f seed (by change 5498754 ≤ f.WF; omega) (by change f.WF ≤ 5500222; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p46 80000000000000000 42000 _ _ _ b2p46_q1 f seed (by change 5500223 ≤ f.WF; omega) (by change f.WF ≤ 5501642; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p46 160000000000000000 42000 _ _ _ b2p46_q2 f seed (by change 5500223 ≤ f.WF; omega) (by change f.WF ≤ 5501642; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5502999 : f.WF ≤ 5502999
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p47 80000000000000000 42000 _ _ _ b2p47_q1 f seed (by change 5501643 ≤ f.WF; omega) (by change f.WF ≤ 5502999; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p47 160000000000000000 42000 _ _ _ b2p47_q2 f seed (by change 5501643 ≤ f.WF; omega) (by change f.WF ≤ 5502999; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p48 80000000000000000 42000 _ _ _ b2p48_q1 f seed (by change 5503000 ≤ f.WF; omega) (by change f.WF ≤ 5504266; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p48 160000000000000000 42000 _ _ _ b2p48_q2 f seed (by change 5503000 ≤ f.WF; omega) (by change f.WF ≤ 5504266; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5508814 : f.WF ≤ 5508814
          ·
            by_cases h_5506675 : f.WF ≤ 5506675
            ·
              by_cases h_5505491 : f.WF ≤ 5505491
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p49 80000000000000000 42000 _ _ _ b2p49_q1 f seed (by change 5504267 ≤ f.WF; omega) (by change f.WF ≤ 5505491; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p49 160000000000000000 42000 _ _ _ b2p49_q2 f seed (by change 5504267 ≤ f.WF; omega) (by change f.WF ≤ 5505491; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p50 80000000000000000 42000 _ _ _ b2p50_q1 f seed (by change 5505492 ≤ f.WF; omega) (by change f.WF ≤ 5506675; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p50 160000000000000000 42000 _ _ _ b2p50_q2 f seed (by change 5505492 ≤ f.WF; omega) (by change f.WF ≤ 5506675; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5507768 : f.WF ≤ 5507768
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p51 80000000000000000 42000 _ _ _ b2p51_q1 f seed (by change 5506676 ≤ f.WF; omega) (by change f.WF ≤ 5507768; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p51 160000000000000000 42000 _ _ _ b2p51_q2 f seed (by change 5506676 ≤ f.WF; omega) (by change f.WF ≤ 5507768; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p52 80000000000000000 42000 _ _ _ b2p52_q1 f seed (by change 5507769 ≤ f.WF; omega) (by change f.WF ≤ 5508814; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p52 160000000000000000 42000 _ _ _ b2p52_q2 f seed (by change 5507769 ≤ f.WF; omega) (by change f.WF ≤ 5508814; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5510803 : f.WF ≤ 5510803
            ·
              by_cases h_5509825 : f.WF ≤ 5509825
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p53 80000000000000000 42000 _ _ _ b2p53_q1 f seed (by change 5508815 ≤ f.WF; omega) (by change f.WF ≤ 5509825; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p53 160000000000000000 42000 _ _ _ b2p53_q2 f seed (by change 5508815 ≤ f.WF; omega) (by change f.WF ≤ 5509825; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p54 80000000000000000 42000 _ _ _ b2p54_q1 f seed (by change 5509826 ≤ f.WF; omega) (by change f.WF ≤ 5510803; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p54 160000000000000000 42000 _ _ _ b2p54_q2 f seed (by change 5509826 ≤ f.WF; omega) (by change f.WF ≤ 5510803; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5511710 : f.WF ≤ 5511710
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p55 80000000000000000 42000 _ _ _ b2p55_q1 f seed (by change 5510804 ≤ f.WF; omega) (by change f.WF ≤ 5511710; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p55 160000000000000000 42000 _ _ _ b2p55_q2 f seed (by change 5510804 ≤ f.WF; omega) (by change f.WF ≤ 5511710; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p56 80000000000000000 42000 _ _ _ b2p56_q1 f seed (by change 5511711 ≤ f.WF; omega) (by change f.WF ≤ 5512561; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p56 160000000000000000 42000 _ _ _ b2p56_q2 f seed (by change 5511711 ≤ f.WF; omega) (by change f.WF ≤ 5512561; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5525362 : f.WF ≤ 5525362
    ·
      by_cases h_5521114 : f.WF ≤ 5521114
      ·
        by_cases h_5517565 : f.WF ≤ 5517565
        ·
          by_cases h_5514948 : f.WF ≤ 5514948
          ·
            by_cases h_5513384 : f.WF ≤ 5513384
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p57 80000000000000000 42000 _ _ _ b2p57_q1 f seed (by change 5512562 ≤ f.WF; omega) (by change f.WF ≤ 5513384; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p57 160000000000000000 42000 _ _ _ b2p57_q2 f seed (by change 5512562 ≤ f.WF; omega) (by change f.WF ≤ 5513384; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5514179 : f.WF ≤ 5514179
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p58 80000000000000000 42000 _ _ _ b2p58_q1 f seed (by change 5513385 ≤ f.WF; omega) (by change f.WF ≤ 5514179; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p58 160000000000000000 42000 _ _ _ b2p58_q2 f seed (by change 5513385 ≤ f.WF; omega) (by change f.WF ≤ 5514179; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p59 80000000000000000 42000 _ _ _ b2p59_q1 f seed (by change 5514180 ≤ f.WF; omega) (by change f.WF ≤ 5514948; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p59 160000000000000000 42000 _ _ _ b2p59_q2 f seed (by change 5514180 ≤ f.WF; omega) (by change f.WF ≤ 5514948; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5516322 : f.WF ≤ 5516322
            ·
              by_cases h_5515667 : f.WF ≤ 5515667
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p60 80000000000000000 42000 _ _ _ b2p60_q1 f seed (by change 5514949 ≤ f.WF; omega) (by change f.WF ≤ 5515667; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p60 160000000000000000 42000 _ _ _ b2p60_q2 f seed (by change 5514949 ≤ f.WF; omega) (by change f.WF ≤ 5515667; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p61 80000000000000000 42000 _ _ _ b2p61_q1 f seed (by change 5515668 ≤ f.WF; omega) (by change f.WF ≤ 5516322; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p61 160000000000000000 42000 _ _ _ b2p61_q2 f seed (by change 5515668 ≤ f.WF; omega) (by change f.WF ≤ 5516322; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5516954 : f.WF ≤ 5516954
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p62 80000000000000000 42000 _ _ _ b2p62_q1 f seed (by change 5516323 ≤ f.WF; omega) (by change f.WF ≤ 5516954; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p62 160000000000000000 42000 _ _ _ b2p62_q2 f seed (by change 5516323 ≤ f.WF; omega) (by change f.WF ≤ 5516954; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p63 80000000000000000 42000 _ _ _ b2p63_q1 f seed (by change 5516955 ≤ f.WF; omega) (by change f.WF ≤ 5517565; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p63 160000000000000000 42000 _ _ _ b2p63_q2 f seed (by change 5516955 ≤ f.WF; omega) (by change f.WF ≤ 5517565; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5519279 : f.WF ≤ 5519279
          ·
            by_cases h_5518156 : f.WF ≤ 5518156
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p64 80000000000000000 42000 _ _ _ b2p64_q1 f seed (by change 5517566 ≤ f.WF; omega) (by change f.WF ≤ 5518156; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p64 160000000000000000 42000 _ _ _ b2p64_q2 f seed (by change 5517566 ≤ f.WF; omega) (by change f.WF ≤ 5518156; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5518727 : f.WF ≤ 5518727
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p65 80000000000000000 42000 _ _ _ b2p65_q1 f seed (by change 5518157 ≤ f.WF; omega) (by change f.WF ≤ 5518727; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p65 160000000000000000 42000 _ _ _ b2p65_q2 f seed (by change 5518157 ≤ f.WF; omega) (by change f.WF ≤ 5518727; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p66 80000000000000000 42000 _ _ _ b2p66_q1 f seed (by change 5518728 ≤ f.WF; omega) (by change f.WF ≤ 5519279; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p66 160000000000000000 42000 _ _ _ b2p66_q2 f seed (by change 5518728 ≤ f.WF; omega) (by change f.WF ≤ 5519279; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5520258 : f.WF ≤ 5520258
            ·
              by_cases h_5519791 : f.WF ≤ 5519791
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p67 80000000000000000 42000 _ _ _ b2p67_q1 f seed (by change 5519280 ≤ f.WF; omega) (by change f.WF ≤ 5519791; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p67 160000000000000000 42000 _ _ _ b2p67_q2 f seed (by change 5519280 ≤ f.WF; omega) (by change f.WF ≤ 5519791; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p68 80000000000000000 42000 _ _ _ b2p68_q1 f seed (by change 5519792 ≤ f.WF; omega) (by change f.WF ≤ 5520258; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p68 160000000000000000 42000 _ _ _ b2p68_q2 f seed (by change 5519792 ≤ f.WF; omega) (by change f.WF ≤ 5520258; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5520693 : f.WF ≤ 5520693
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p69 80000000000000000 42000 _ _ _ b2p69_q1 f seed (by change 5520259 ≤ f.WF; omega) (by change f.WF ≤ 5520693; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p69 160000000000000000 42000 _ _ _ b2p69_q2 f seed (by change 5520259 ≤ f.WF; omega) (by change f.WF ≤ 5520693; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p70 80000000000000000 42000 _ _ _ b2p70_q1 f seed (by change 5520694 ≤ f.WF; omega) (by change f.WF ≤ 5521114; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p70 160000000000000000 42000 _ _ _ b2p70_q2 f seed (by change 5520694 ≤ f.WF; omega) (by change f.WF ≤ 5521114; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5523685 : f.WF ≤ 5523685
        ·
          by_cases h_5522293 : f.WF ≤ 5522293
          ·
            by_cases h_5521520 : f.WF ≤ 5521520
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p71 80000000000000000 42000 _ _ _ b2p71_q1 f seed (by change 5521115 ≤ f.WF; omega) (by change f.WF ≤ 5521520; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p71 160000000000000000 42000 _ _ _ b2p71_q2 f seed (by change 5521115 ≤ f.WF; omega) (by change f.WF ≤ 5521520; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5521913 : f.WF ≤ 5521913
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p72 80000000000000000 42000 _ _ _ b2p72_q1 f seed (by change 5521521 ≤ f.WF; omega) (by change f.WF ≤ 5521913; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p72 160000000000000000 42000 _ _ _ b2p72_q2 f seed (by change 5521521 ≤ f.WF; omega) (by change f.WF ≤ 5521913; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p73 80000000000000000 42000 _ _ _ b2p73_q1 f seed (by change 5521914 ≤ f.WF; omega) (by change f.WF ≤ 5522293; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p73 160000000000000000 42000 _ _ _ b2p73_q2 f seed (by change 5521914 ≤ f.WF; omega) (by change f.WF ≤ 5522293; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5523015 : f.WF ≤ 5523015
            ·
              by_cases h_5522660 : f.WF ≤ 5522660
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p74 80000000000000000 42000 _ _ _ b2p74_q1 f seed (by change 5522294 ≤ f.WF; omega) (by change f.WF ≤ 5522660; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p74 160000000000000000 42000 _ _ _ b2p74_q2 f seed (by change 5522294 ≤ f.WF; omega) (by change f.WF ≤ 5522660; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p75 80000000000000000 42000 _ _ _ b2p75_q1 f seed (by change 5522661 ≤ f.WF; omega) (by change f.WF ≤ 5523015; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p75 160000000000000000 42000 _ _ _ b2p75_q2 f seed (by change 5522661 ≤ f.WF; omega) (by change f.WF ≤ 5523015; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5523358 : f.WF ≤ 5523358
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p76 80000000000000000 42000 _ _ _ b2p76_q1 f seed (by change 5523016 ≤ f.WF; omega) (by change f.WF ≤ 5523358; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p76 160000000000000000 42000 _ _ _ b2p76_q2 f seed (by change 5523016 ≤ f.WF; omega) (by change f.WF ≤ 5523358; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p77 80000000000000000 42000 _ _ _ b2p77_q1 f seed (by change 5523359 ≤ f.WF; omega) (by change f.WF ≤ 5523685; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p77 160000000000000000 42000 _ _ _ b2p77_q2 f seed (by change 5523359 ≤ f.WF; omega) (by change f.WF ≤ 5523685; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5524503 : f.WF ≤ 5524503
          ·
            by_cases h_5523983 : f.WF ≤ 5523983
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p78 80000000000000000 42000 _ _ _ b2p78_q1 f seed (by change 5523686 ≤ f.WF; omega) (by change f.WF ≤ 5523983; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p78 160000000000000000 42000 _ _ _ b2p78_q2 f seed (by change 5523686 ≤ f.WF; omega) (by change f.WF ≤ 5523983; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5524255 : f.WF ≤ 5524255
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p79 80000000000000000 42000 _ _ _ b2p79_q1 f seed (by change 5523984 ≤ f.WF; omega) (by change f.WF ≤ 5524255; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p79 160000000000000000 42000 _ _ _ b2p79_q2 f seed (by change 5523984 ≤ f.WF; omega) (by change f.WF ≤ 5524255; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p80 80000000000000000 42000 _ _ _ b2p80_q1 f seed (by change 5524256 ≤ f.WF; omega) (by change f.WF ≤ 5524503; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p80 160000000000000000 42000 _ _ _ b2p80_q2 f seed (by change 5524256 ≤ f.WF; omega) (by change f.WF ≤ 5524503; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5524947 : f.WF ≤ 5524947
            ·
              by_cases h_5524729 : f.WF ≤ 5524729
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p81 80000000000000000 42000 _ _ _ b2p81_q1 f seed (by change 5524504 ≤ f.WF; omega) (by change f.WF ≤ 5524729; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p81 160000000000000000 42000 _ _ _ b2p81_q2 f seed (by change 5524504 ≤ f.WF; omega) (by change f.WF ≤ 5524729; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p82 80000000000000000 42000 _ _ _ b2p82_q1 f seed (by change 5524730 ≤ f.WF; omega) (by change f.WF ≤ 5524947; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p82 160000000000000000 42000 _ _ _ b2p82_q2 f seed (by change 5524730 ≤ f.WF; omega) (by change f.WF ≤ 5524947; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5525158 : f.WF ≤ 5525158
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p83 80000000000000000 42000 _ _ _ b2p83_q1 f seed (by change 5524948 ≤ f.WF; omega) (by change f.WF ≤ 5525158; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p83 160000000000000000 42000 _ _ _ b2p83_q2 f seed (by change 5524948 ≤ f.WF; omega) (by change f.WF ≤ 5525158; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p84 80000000000000000 42000 _ _ _ b2p84_q1 f seed (by change 5525159 ≤ f.WF; omega) (by change f.WF ≤ 5525362; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p84 160000000000000000 42000 _ _ _ b2p84_q2 f seed (by change 5525159 ≤ f.WF; omega) (by change f.WF ≤ 5525362; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5527593 : f.WF ≤ 5527593
      ·
        by_cases h_5526610 : f.WF ≤ 5526610
        ·
          by_cases h_5525933 : f.WF ≤ 5525933
          ·
            by_cases h_5525559 : f.WF ≤ 5525559
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p85 80000000000000000 42000 _ _ _ b2p85_q1 f seed (by change 5525363 ≤ f.WF; omega) (by change f.WF ≤ 5525559; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p85 160000000000000000 42000 _ _ _ b2p85_q2 f seed (by change 5525363 ≤ f.WF; omega) (by change f.WF ≤ 5525559; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5525749 : f.WF ≤ 5525749
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p86 80000000000000000 42000 _ _ _ b2p86_q1 f seed (by change 5525560 ≤ f.WF; omega) (by change f.WF ≤ 5525749; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p86 160000000000000000 42000 _ _ _ b2p86_q2 f seed (by change 5525560 ≤ f.WF; omega) (by change f.WF ≤ 5525749; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p87 80000000000000000 42000 _ _ _ b2p87_q1 f seed (by change 5525750 ≤ f.WF; omega) (by change f.WF ≤ 5525933; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p87 160000000000000000 42000 _ _ _ b2p87_q2 f seed (by change 5525750 ≤ f.WF; omega) (by change f.WF ≤ 5525933; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5526283 : f.WF ≤ 5526283
            ·
              by_cases h_5526111 : f.WF ≤ 5526111
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p88 80000000000000000 42000 _ _ _ b2p88_q1 f seed (by change 5525934 ≤ f.WF; omega) (by change f.WF ≤ 5526111; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p88 160000000000000000 42000 _ _ _ b2p88_q2 f seed (by change 5525934 ≤ f.WF; omega) (by change f.WF ≤ 5526111; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p89 80000000000000000 42000 _ _ _ b2p89_q1 f seed (by change 5526112 ≤ f.WF; omega) (by change f.WF ≤ 5526283; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p89 160000000000000000 42000 _ _ _ b2p89_q2 f seed (by change 5526112 ≤ f.WF; omega) (by change f.WF ≤ 5526283; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5526449 : f.WF ≤ 5526449
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p90 80000000000000000 42000 _ _ _ b2p90_q1 f seed (by change 5526284 ≤ f.WF; omega) (by change f.WF ≤ 5526449; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p90 160000000000000000 42000 _ _ _ b2p90_q2 f seed (by change 5526284 ≤ f.WF; omega) (by change f.WF ≤ 5526449; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p91 80000000000000000 42000 _ _ _ b2p91_q1 f seed (by change 5526450 ≤ f.WF; omega) (by change f.WF ≤ 5526610; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p91 160000000000000000 42000 _ _ _ b2p91_q2 f seed (by change 5526450 ≤ f.WF; omega) (by change f.WF ≤ 5526610; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5527060 : f.WF ≤ 5527060
          ·
            by_cases h_5526765 : f.WF ≤ 5526765
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p92 80000000000000000 42000 _ _ _ b2p92_q1 f seed (by change 5526611 ≤ f.WF; omega) (by change f.WF ≤ 5526765; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p92 160000000000000000 42000 _ _ _ b2p92_q2 f seed (by change 5526611 ≤ f.WF; omega) (by change f.WF ≤ 5526765; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5526915 : f.WF ≤ 5526915
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p93 80000000000000000 42000 _ _ _ b2p93_q1 f seed (by change 5526766 ≤ f.WF; omega) (by change f.WF ≤ 5526915; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p93 160000000000000000 42000 _ _ _ b2p93_q2 f seed (by change 5526766 ≤ f.WF; omega) (by change f.WF ≤ 5526915; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p94 80000000000000000 42000 _ _ _ b2p94_q1 f seed (by change 5526916 ≤ f.WF; omega) (by change f.WF ≤ 5527060; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p94 160000000000000000 42000 _ _ _ b2p94_q2 f seed (by change 5526916 ≤ f.WF; omega) (by change f.WF ≤ 5527060; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5527335 : f.WF ≤ 5527335
            ·
              by_cases h_5527200 : f.WF ≤ 5527200
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p95 80000000000000000 42000 _ _ _ b2p95_q1 f seed (by change 5527061 ≤ f.WF; omega) (by change f.WF ≤ 5527200; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p95 160000000000000000 42000 _ _ _ b2p95_q2 f seed (by change 5527061 ≤ f.WF; omega) (by change f.WF ≤ 5527200; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p96 80000000000000000 42000 _ _ _ b2p96_q1 f seed (by change 5527201 ≤ f.WF; omega) (by change f.WF ≤ 5527335; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p96 160000000000000000 42000 _ _ _ b2p96_q2 f seed (by change 5527201 ≤ f.WF; omega) (by change f.WF ≤ 5527335; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5527466 : f.WF ≤ 5527466
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p97 80000000000000000 42000 _ _ _ b2p97_q1 f seed (by change 5527336 ≤ f.WF; omega) (by change f.WF ≤ 5527466; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p97 160000000000000000 42000 _ _ _ b2p97_q2 f seed (by change 5527336 ≤ f.WF; omega) (by change f.WF ≤ 5527466; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p98 80000000000000000 42000 _ _ _ b2p98_q1 f seed (by change 5527467 ≤ f.WF; omega) (by change f.WF ≤ 5527593; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p98 160000000000000000 42000 _ _ _ b2p98_q2 f seed (by change 5527467 ≤ f.WF; omega) (by change f.WF ≤ 5527593; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5530761 : f.WF ≤ 5530761
        ·
          by_cases h_5528126 : f.WF ≤ 5528126
          ·
            by_cases h_5527715 : f.WF ≤ 5527715
            ·
              rcases hq with rfl | rfl
              · exact labels_of_p64_ticket (Or.inl rfl) b2p99 80000000000000000 42000 _ _ _ b2p99_q1 f seed (by change 5527594 ≤ f.WF; omega) (by change f.WF ≤ 5527715; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_p64_ticket (Or.inr rfl) b2p99 160000000000000000 42000 _ _ _ b2p99_q2 f seed (by change 5527594 ≤ f.WF; omega) (by change f.WF ≤ 5527715; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5527883 : f.WF ≤ 5527883
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p100 80000000000000000 42000 _ _ _ b2p100_q1 f seed (by change 5527716 ≤ f.WF; omega) (by change f.WF ≤ 5527883; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p100 160000000000000000 42000 _ _ _ b2p100_q2 f seed (by change 5527716 ≤ f.WF; omega) (by change f.WF ≤ 5527883; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p101 80000000000000000 42000 _ _ _ b2p101_q1 f seed (by change 5527884 ≤ f.WF; omega) (by change f.WF ≤ 5528126; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p101 160000000000000000 42000 _ _ _ b2p101_q2 f seed (by change 5527884 ≤ f.WF; omega) (by change f.WF ≤ 5528126; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5528981 : f.WF ≤ 5528981
            ·
              by_cases h_5528476 : f.WF ≤ 5528476
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p102 80000000000000000 42000 _ _ _ b2p102_q1 f seed (by change 5528127 ≤ f.WF; omega) (by change f.WF ≤ 5528476; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p102 160000000000000000 42000 _ _ _ b2p102_q2 f seed (by change 5528127 ≤ f.WF; omega) (by change f.WF ≤ 5528476; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p103 80000000000000000 42000 _ _ _ b2p103_q1 f seed (by change 5528477 ≤ f.WF; omega) (by change f.WF ≤ 5528981; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p103 160000000000000000 42000 _ _ _ b2p103_q2 f seed (by change 5528477 ≤ f.WF; omega) (by change f.WF ≤ 5528981; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5529710 : f.WF ≤ 5529710
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p104 80000000000000000 42000 _ _ _ b2p104_q1 f seed (by change 5528982 ≤ f.WF; omega) (by change f.WF ≤ 5529710; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p104 160000000000000000 42000 _ _ _ b2p104_q2 f seed (by change 5528982 ≤ f.WF; omega) (by change f.WF ≤ 5529710; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p105 80000000000000000 42000 _ _ _ b2p105_q1 f seed (by change 5529711 ≤ f.WF; omega) (by change f.WF ≤ 5530761; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p105 160000000000000000 42000 _ _ _ b2p105_q2 f seed (by change 5529711 ≤ f.WF; omega) (by change f.WF ≤ 5530761; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5542170 : f.WF ≤ 5542170
          ·
            by_cases h_5534464 : f.WF ≤ 5534464
            ·
              by_cases h_5532277 : f.WF ≤ 5532277
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p106 80000000000000000 42000 _ _ _ b2p106_q1 f seed (by change 5530762 ≤ f.WF; omega) (by change f.WF ≤ 5532277; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p106 160000000000000000 42000 _ _ _ b2p106_q2 f seed (by change 5530762 ≤ f.WF; omega) (by change f.WF ≤ 5532277; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p107 80000000000000000 42000 _ _ _ b2p107_q1 f seed (by change 5532278 ≤ f.WF; omega) (by change f.WF ≤ 5534464; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p107 160000000000000000 42000 _ _ _ b2p107_q2 f seed (by change 5532278 ≤ f.WF; omega) (by change f.WF ≤ 5534464; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5537619 : f.WF ≤ 5537619
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p108 80000000000000000 42000 _ _ _ b2p108_q1 f seed (by change 5534465 ≤ f.WF; omega) (by change f.WF ≤ 5537619; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p108 160000000000000000 42000 _ _ _ b2p108_q2 f seed (by change 5534465 ≤ f.WF; omega) (by change f.WF ≤ 5537619; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p109 80000000000000000 42000 _ _ _ b2p109_q1 f seed (by change 5537620 ≤ f.WF; omega) (by change f.WF ≤ 5542170; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p109 160000000000000000 42000 _ _ _ b2p109_q2 f seed (by change 5537620 ≤ f.WF; omega) (by change f.WF ≤ 5542170; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5558200 : f.WF ≤ 5558200
            ·
              by_cases h_5548734 : f.WF ≤ 5548734
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p110 80000000000000000 42000 _ _ _ b2p110_q1 f seed (by change 5542171 ≤ f.WF; omega) (by change f.WF ≤ 5548734; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p110 160000000000000000 42000 _ _ _ b2p110_q2 f seed (by change 5542171 ≤ f.WF; omega) (by change f.WF ≤ 5548734; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p111 80000000000000000 42000 _ _ _ b2p111_q1 f seed (by change 5548735 ≤ f.WF; omega) (by change f.WF ≤ 5558200; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p111 160000000000000000 42000 _ _ _ b2p111_q2 f seed (by change 5548735 ≤ f.WF; omega) (by change f.WF ≤ 5558200; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5571852 : f.WF ≤ 5571852
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p112 80000000000000000 42000 _ _ _ b2p112_q1 f seed (by change 5558201 ≤ f.WF; omega) (by change f.WF ≤ 5571852; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p112 160000000000000000 42000 _ _ _ b2p112_q2 f seed (by change 5558201 ≤ f.WF; omega) (by change f.WF ≤ 5571852; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl | rfl
                · exact labels_of_p64_ticket (Or.inl rfl) b2p113 80000000000000000 42000 _ _ _ b2p113_q1 f seed (by change 5571853 ≤ f.WF; omega) (by change f.WF ≤ 5872020; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_p64_ticket (Or.inr rfl) b2p113 160000000000000000 42000 _ _ _ b2p113_q2 f seed (by change 5571853 ≤ f.WF; omega) (by change f.WF ≤ 5872020; omega) ncap S P Az deg onF many agree bad forced gap

private theorem band2HiLabels {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F ≤ 40 * q)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 25000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, 1481386 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z ∈ S, ∀ i, f.k i = 3 → i ∈ Az z)
    (gap : ∀ z ∈ S, 42000 ≤ G_val f.WF f.k (Az z)) :
    S.card ≤ 119000000000000000 * q := by
  by_cases h_5472605 : f.WF ≤ 5472605
  ·
    by_cases h_5376036 : f.WF ≤ 5376036
    ·
      by_cases h_5303124 : f.WF ≤ 5303124
      ·
        by_cases h_5274256 : f.WF ≤ 5274256
        ·
          rcases hq with rfl | rfl
          · exact labels_of_ticket (Or.inl rfl) b2h0 119000000000000000 _ _ b2h0_q1 f seed (by change 5242874 ≤ f.WF; omega) (by change f.WF ≤ 5274256; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) b2h0 238000000000000000 _ _ b2h0_q2 f seed (by change 5242874 ≤ f.WF; omega) (by change f.WF ≤ 5274256; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl | rfl
          · exact labels_of_ticket (Or.inl rfl) b2h1 119000000000000000 _ _ b2h1_q1 f seed (by change 5274257 ≤ f.WF; omega) (by change f.WF ≤ 5303124; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) b2h1 238000000000000000 _ _ b2h1_q2 f seed (by change 5274257 ≤ f.WF; omega) (by change f.WF ≤ 5303124; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5329624 : f.WF ≤ 5329624
        ·
          rcases hq with rfl | rfl
          · exact labels_of_ticket (Or.inl rfl) b2h2 119000000000000000 _ _ b2h2_q1 f seed (by change 5303125 ≤ f.WF; omega) (by change f.WF ≤ 5329624; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) b2h2 238000000000000000 _ _ b2h2_q2 f seed (by change 5303125 ≤ f.WF; omega) (by change f.WF ≤ 5329624; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5353867 : f.WF ≤ 5353867
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h3 119000000000000000 _ _ b2h3_q1 f seed (by change 5329625 ≤ f.WF; omega) (by change f.WF ≤ 5353867; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h3 238000000000000000 _ _ b2h3_q2 f seed (by change 5329625 ≤ f.WF; omega) (by change f.WF ≤ 5353867; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h4 119000000000000000 _ _ b2h4_q1 f seed (by change 5353868 ≤ f.WF; omega) (by change f.WF ≤ 5376036; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h4 238000000000000000 _ _ b2h4_q2 f seed (by change 5353868 ≤ f.WF; omega) (by change f.WF ≤ 5376036; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5431301 : f.WF ≤ 5431301
      ·
        by_cases h_5396225 : f.WF ≤ 5396225
        ·
          rcases hq with rfl | rfl
          · exact labels_of_ticket (Or.inl rfl) b2h5 119000000000000000 _ _ b2h5_q1 f seed (by change 5376037 ≤ f.WF; omega) (by change f.WF ≤ 5396225; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) b2h5 238000000000000000 _ _ b2h5_q2 f seed (by change 5376037 ≤ f.WF; omega) (by change f.WF ≤ 5396225; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5414607 : f.WF ≤ 5414607
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h6 119000000000000000 _ _ b2h6_q1 f seed (by change 5396226 ≤ f.WF; omega) (by change f.WF ≤ 5414607; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h6 238000000000000000 _ _ b2h6_q2 f seed (by change 5396226 ≤ f.WF; omega) (by change f.WF ≤ 5414607; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h7 119000000000000000 _ _ b2h7_q1 f seed (by change 5414608 ≤ f.WF; omega) (by change f.WF ≤ 5431301; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h7 238000000000000000 _ _ b2h7_q2 f seed (by change 5414608 ≤ f.WF; omega) (by change f.WF ≤ 5431301; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5446466 : f.WF ≤ 5446466
        ·
          rcases hq with rfl | rfl
          · exact labels_of_ticket (Or.inl rfl) b2h8 119000000000000000 _ _ b2h8_q1 f seed (by change 5431302 ≤ f.WF; omega) (by change f.WF ≤ 5446466; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) b2h8 238000000000000000 _ _ b2h8_q2 f seed (by change 5431302 ≤ f.WF; omega) (by change f.WF ≤ 5446466; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5460182 : f.WF ≤ 5460182
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h9 119000000000000000 _ _ b2h9_q1 f seed (by change 5446467 ≤ f.WF; omega) (by change f.WF ≤ 5460182; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h9 238000000000000000 _ _ b2h9_q2 f seed (by change 5446467 ≤ f.WF; omega) (by change f.WF ≤ 5460182; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h10 119000000000000000 _ _ b2h10_q1 f seed (by change 5460183 ≤ f.WF; omega) (by change f.WF ≤ 5472605; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h10 238000000000000000 _ _ b2h10_q2 f seed (by change 5460183 ≤ f.WF; omega) (by change f.WF ≤ 5472605; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5525458 : f.WF ≤ 5525458
    ·
      by_cases h_5503115 : f.WF ≤ 5503115
      ·
        by_cases h_5483828 : f.WF ≤ 5483828
        ·
          rcases hq with rfl | rfl
          · exact labels_of_ticket (Or.inl rfl) b2h11 119000000000000000 _ _ b2h11_q1 f seed (by change 5472606 ≤ f.WF; omega) (by change f.WF ≤ 5483828; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) b2h11 238000000000000000 _ _ b2h11_q2 f seed (by change 5472606 ≤ f.WF; omega) (by change f.WF ≤ 5483828; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5493939 : f.WF ≤ 5493939
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h12 119000000000000000 _ _ b2h12_q1 f seed (by change 5483829 ≤ f.WF; omega) (by change f.WF ≤ 5493939; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h12 238000000000000000 _ _ b2h12_q2 f seed (by change 5483829 ≤ f.WF; omega) (by change f.WF ≤ 5493939; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h13 119000000000000000 _ _ b2h13_q1 f seed (by change 5493940 ≤ f.WF; omega) (by change f.WF ≤ 5503115; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h13 238000000000000000 _ _ b2h13_q2 f seed (by change 5493940 ≤ f.WF; omega) (by change f.WF ≤ 5503115; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5511330 : f.WF ≤ 5511330
        ·
          rcases hq with rfl | rfl
          · exact labels_of_ticket (Or.inl rfl) b2h14 119000000000000000 _ _ b2h14_q1 f seed (by change 5503116 ≤ f.WF; omega) (by change f.WF ≤ 5511330; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) b2h14 238000000000000000 _ _ b2h14_q2 f seed (by change 5503116 ≤ f.WF; omega) (by change f.WF ≤ 5511330; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5518757 : f.WF ≤ 5518757
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h15 119000000000000000 _ _ b2h15_q1 f seed (by change 5511331 ≤ f.WF; omega) (by change f.WF ≤ 5518757; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h15 238000000000000000 _ _ b2h15_q2 f seed (by change 5511331 ≤ f.WF; omega) (by change f.WF ≤ 5518757; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h16 119000000000000000 _ _ b2h16_q1 f seed (by change 5518758 ≤ f.WF; omega) (by change f.WF ≤ 5525458; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h16 238000000000000000 _ _ b2h16_q2 f seed (by change 5518758 ≤ f.WF; omega) (by change f.WF ≤ 5525458; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5547190 : f.WF ≤ 5547190
      ·
        by_cases h_5531491 : f.WF ≤ 5531491
        ·
          rcases hq with rfl | rfl
          · exact labels_of_ticket (Or.inl rfl) b2h17 119000000000000000 _ _ b2h17_q1 f seed (by change 5525459 ≤ f.WF; omega) (by change f.WF ≤ 5531491; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) b2h17 238000000000000000 _ _ b2h17_q2 f seed (by change 5525459 ≤ f.WF; omega) (by change f.WF ≤ 5531491; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5537920 : f.WF ≤ 5537920
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h18 119000000000000000 _ _ b2h18_q1 f seed (by change 5531492 ≤ f.WF; omega) (by change f.WF ≤ 5537920; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h18 238000000000000000 _ _ b2h18_q2 f seed (by change 5531492 ≤ f.WF; omega) (by change f.WF ≤ 5537920; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h19 119000000000000000 _ _ b2h19_q1 f seed (by change 5537921 ≤ f.WF; omega) (by change f.WF ≤ 5547190; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h19 238000000000000000 _ _ b2h19_q2 f seed (by change 5537921 ≤ f.WF; omega) (by change f.WF ≤ 5547190; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5560558 : f.WF ≤ 5560558
        ·
          rcases hq with rfl | rfl
          · exact labels_of_ticket (Or.inl rfl) b2h20 119000000000000000 _ _ b2h20_q1 f seed (by change 5547191 ≤ f.WF; omega) (by change f.WF ≤ 5560558; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) b2h20 238000000000000000 _ _ b2h20_q2 f seed (by change 5547191 ≤ f.WF; omega) (by change f.WF ≤ 5560558; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5579834 : f.WF ≤ 5579834
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h21 119000000000000000 _ _ b2h21_q1 f seed (by change 5560559 ≤ f.WF; omega) (by change f.WF ≤ 5579834; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h21 238000000000000000 _ _ b2h21_q2 f seed (by change 5560559 ≤ f.WF; omega) (by change f.WF ≤ 5579834; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl | rfl
            · exact labels_of_ticket (Or.inl rfl) b2h22 119000000000000000 _ _ b2h22_q1 f seed (by change 5579835 ≤ f.WF; omega) (by change f.WF ≤ 5872020; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) b2h22 238000000000000000 _ _ b2h22_q2 f seed (by change 5579835 ≤ f.WF; omega) (by change f.WF ≤ 5872020; omega) ncap S P Az deg onF many agree bad forced gap

theorem band2OriginalLabels {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F ≤ 40 * q)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 25000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, 1481386 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z ∈ S, ∀ i, f.k i = 3 → i ∈ Az z)
    (gap : ∀ z ∈ S, 35000 ≤ B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card ≤ 199999000000000000 * q := by
  classical
  let Smid := S.filter fun z => G_val f.WF f.k (Az z) ≤ 42000
  let Shi := S.filter fun z => 42000 ≤ G_val f.WF f.k (Az z)
  have hmid : Smid.card ≤ 80000000000000000 * q :=
    band2MidLabels hq f seed low high ncap Smid P Az
      (fun z hz => deg z (Finset.mem_filter.mp hz).1)
      (fun z hz => onF z (Finset.mem_filter.mp hz).1)
      (fun z hz => many z (Finset.mem_filter.mp hz).1)
      (fun z hz => agree z (Finset.mem_filter.mp hz).1)
      (fun z hz => bad z (Finset.mem_filter.mp hz).1)
      (fun z hz => forced z (Finset.mem_filter.mp hz).1)
      (fun z hz => ⟨gap z (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩)
  have hhi : Shi.card ≤ 119000000000000000 * q :=
    band2HiLabels hq f seed low high ncap Shi P Az
      (fun z hz => deg z (Finset.mem_filter.mp hz).1)
      (fun z hz => onF z (Finset.mem_filter.mp hz).1)
      (fun z hz => many z (Finset.mem_filter.mp hz).1)
      (fun z hz i hi => (agree z (Finset.mem_filter.mp hz).1 i).mp hi)
      (fun z hz => bad z (Finset.mem_filter.mp hz).1)
      (fun z hz => forced z (Finset.mem_filter.mp hz).1)
      (fun z hz => (Finset.mem_filter.mp hz).2)
  have hcov : S ⊆ Smid ∪ Shi := by
    intro z hz
    by_cases h : G_val f.WF f.k (Az z) ≤ 42000
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, by omega⟩)
  have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le Smid Shi)
  omega

theorem band2OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 25000)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481386 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 35000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases h_5512561 : f.WF ≤ 5512561
  ·
    by_cases h_5459184 : f.WF ≤ 5459184
    ·
      by_cases h_5394586 : f.WF ≤ 5394586
      ·
        by_cases h_5341649 : f.WF ≤ 5341649
        ·
          by_cases h_5292829 : f.WF ≤ 5292829
          ·
            by_cases h_5260992 : f.WF ≤ 5260992
            ·
              exact (scalar_of_p64_ticket b2p0 80000000000000000 42000 _ _ _ b2p0_q1 (by decide) f lift seed (by change 5242874 ≤ f.WF; omega) (by change f.WF ≤ 5260992; omega) ncap S Az deg onF many agree forced gap).trans b2p0_deg
            ·
              by_cases h_5277609 : f.WF ≤ 5277609
              ·
                exact (scalar_of_p64_ticket b2p1 80000000000000000 42000 _ _ _ b2p1_q1 (by decide) f lift seed (by change 5260993 ≤ f.WF; omega) (by change f.WF ≤ 5277609; omega) ncap S Az deg onF many agree forced gap).trans b2p1_deg
              ·
                exact (scalar_of_p64_ticket b2p2 80000000000000000 42000 _ _ _ b2p2_q1 (by decide) f lift seed (by change 5277610 ≤ f.WF; omega) (by change f.WF ≤ 5292829; omega) ncap S Az deg onF many agree forced gap).trans b2p2_deg
          ·
            by_cases h_5319457 : f.WF ≤ 5319457
            ·
              by_cases h_5306748 : f.WF ≤ 5306748
              ·
                exact (scalar_of_p64_ticket b2p3 80000000000000000 42000 _ _ _ b2p3_q1 (by decide) f lift seed (by change 5292830 ≤ f.WF; omega) (by change f.WF ≤ 5306748; omega) ncap S Az deg onF many agree forced gap).trans b2p3_deg
              ·
                exact (scalar_of_p64_ticket b2p4 80000000000000000 42000 _ _ _ b2p4_q1 (by decide) f lift seed (by change 5306749 ≤ f.WF; omega) (by change f.WF ≤ 5319457; omega) ncap S Az deg onF many agree forced gap).trans b2p4_deg
            ·
              by_cases h_5331063 : f.WF ≤ 5331063
              ·
                exact (scalar_of_p64_ticket b2p5 80000000000000000 42000 _ _ _ b2p5_q1 (by decide) f lift seed (by change 5319458 ≤ f.WF; omega) (by change f.WF ≤ 5331063; omega) ncap S Az deg onF many agree forced gap).trans b2p5_deg
              ·
                exact (scalar_of_p64_ticket b2p6 80000000000000000 42000 _ _ _ b2p6_q1 (by decide) f lift seed (by change 5331064 ≤ f.WF; omega) (by change f.WF ≤ 5341649; omega) ncap S Az deg onF many agree forced gap).trans b2p6_deg
        ·
          by_cases h_5368024 : f.WF ≤ 5368024
          ·
            by_cases h_5351291 : f.WF ≤ 5351291
            ·
              exact (scalar_of_p64_ticket b2p7 80000000000000000 42000 _ _ _ b2p7_q1 (by decide) f lift seed (by change 5341650 ≤ f.WF; omega) (by change f.WF ≤ 5351291; omega) ncap S Az deg onF many agree forced gap).trans b2p7_deg
            ·
              by_cases h_5360061 : f.WF ≤ 5360061
              ·
                exact (scalar_of_p64_ticket b2p8 80000000000000000 42000 _ _ _ b2p8_q1 (by decide) f lift seed (by change 5351292 ≤ f.WF; omega) (by change f.WF ≤ 5360061; omega) ncap S Az deg onF many agree forced gap).trans b2p8_deg
              ·
                exact (scalar_of_p64_ticket b2p9 80000000000000000 42000 _ _ _ b2p9_q1 (by decide) f lift seed (by change 5360062 ≤ f.WF; omega) (by change f.WF ≤ 5368024; omega) ncap S Az deg onF many agree forced gap).trans b2p9_deg
          ·
            by_cases h_5381952 : f.WF ≤ 5381952
            ·
              by_cases h_5375261 : f.WF ≤ 5375261
              ·
                exact (scalar_of_p64_ticket b2p10 80000000000000000 42000 _ _ _ b2p10_q1 (by decide) f lift seed (by change 5368025 ≤ f.WF; omega) (by change f.WF ≤ 5375261; omega) ncap S Az deg onF many agree forced gap).trans b2p10_deg
              ·
                exact (scalar_of_p64_ticket b2p11 80000000000000000 42000 _ _ _ b2p11_q1 (by decide) f lift seed (by change 5375262 ≤ f.WF; omega) (by change f.WF ≤ 5381952; omega) ncap S Az deg onF many agree forced gap).trans b2p11_deg
            ·
              by_cases h_5388398 : f.WF ≤ 5388398
              ·
                exact (scalar_of_p64_ticket b2p12 80000000000000000 42000 _ _ _ b2p12_q1 (by decide) f lift seed (by change 5381953 ≤ f.WF; omega) (by change f.WF ≤ 5388398; omega) ncap S Az deg onF many agree forced gap).trans b2p12_deg
              ·
                exact (scalar_of_p64_ticket b2p13 80000000000000000 42000 _ _ _ b2p13_q1 (by decide) f lift seed (by change 5388399 ≤ f.WF; omega) (by change f.WF ≤ 5394586; omega) ncap S Az deg onF many agree forced gap).trans b2p13_deg
      ·
        by_cases h_5431630 : f.WF ≤ 5431630
        ·
          by_cases h_5411757 : f.WF ≤ 5411757
          ·
            by_cases h_5400541 : f.WF ≤ 5400541
            ·
              exact (scalar_of_p64_ticket b2p14 80000000000000000 42000 _ _ _ b2p14_q1 (by decide) f lift seed (by change 5394587 ≤ f.WF; omega) (by change f.WF ≤ 5400541; omega) ncap S Az deg onF many agree forced gap).trans b2p14_deg
            ·
              by_cases h_5406276 : f.WF ≤ 5406276
              ·
                exact (scalar_of_p64_ticket b2p15 80000000000000000 42000 _ _ _ b2p15_q1 (by decide) f lift seed (by change 5400542 ≤ f.WF; omega) (by change f.WF ≤ 5406276; omega) ncap S Az deg onF many agree forced gap).trans b2p15_deg
              ·
                exact (scalar_of_p64_ticket b2p16 80000000000000000 42000 _ _ _ b2p16_q1 (by decide) f lift seed (by change 5406277 ≤ f.WF; omega) (by change f.WF ≤ 5411757; omega) ncap S Az deg onF many agree forced gap).trans b2p16_deg
          ·
            by_cases h_5422094 : f.WF ≤ 5422094
            ·
              by_cases h_5417028 : f.WF ≤ 5417028
              ·
                exact (scalar_of_p64_ticket b2p17 80000000000000000 42000 _ _ _ b2p17_q1 (by decide) f lift seed (by change 5411758 ≤ f.WF; omega) (by change f.WF ≤ 5417028; omega) ncap S Az deg onF many agree forced gap).trans b2p17_deg
              ·
                exact (scalar_of_p64_ticket b2p18 80000000000000000 42000 _ _ _ b2p18_q1 (by decide) f lift seed (by change 5417029 ≤ f.WF; omega) (by change f.WF ≤ 5422094; omega) ncap S Az deg onF many agree forced gap).trans b2p18_deg
            ·
              by_cases h_5426960 : f.WF ≤ 5426960
              ·
                exact (scalar_of_p64_ticket b2p19 80000000000000000 42000 _ _ _ b2p19_q1 (by decide) f lift seed (by change 5422095 ≤ f.WF; omega) (by change f.WF ≤ 5426960; omega) ncap S Az deg onF many agree forced gap).trans b2p19_deg
              ·
                exact (scalar_of_p64_ticket b2p20 80000000000000000 42000 _ _ _ b2p20_q1 (by decide) f lift seed (by change 5426961 ≤ f.WF; omega) (by change f.WF ≤ 5431630; omega) ncap S Az deg onF many agree forced gap).trans b2p20_deg
        ·
          by_cases h_5444470 : f.WF ≤ 5444470
          ·
            by_cases h_5436097 : f.WF ≤ 5436097
            ·
              exact (scalar_of_p64_ticket b2p21 80000000000000000 42000 _ _ _ b2p21_q1 (by decide) f lift seed (by change 5431631 ≤ f.WF; omega) (by change f.WF ≤ 5436097; omega) ncap S Az deg onF many agree forced gap).trans b2p21_deg
            ·
              by_cases h_5440372 : f.WF ≤ 5440372
              ·
                exact (scalar_of_p64_ticket b2p22 80000000000000000 42000 _ _ _ b2p22_q1 (by decide) f lift seed (by change 5436098 ≤ f.WF; omega) (by change f.WF ≤ 5440372; omega) ncap S Az deg onF many agree forced gap).trans b2p22_deg
              ·
                exact (scalar_of_p64_ticket b2p23 80000000000000000 42000 _ _ _ b2p23_q1 (by decide) f lift seed (by change 5440373 ≤ f.WF; omega) (by change f.WF ≤ 5444470; omega) ncap S Az deg onF many agree forced gap).trans b2p23_deg
          ·
            by_cases h_5452166 : f.WF ≤ 5452166
            ·
              by_cases h_5448405 : f.WF ≤ 5448405
              ·
                exact (scalar_of_p64_ticket b2p24 80000000000000000 42000 _ _ _ b2p24_q1 (by decide) f lift seed (by change 5444471 ≤ f.WF; omega) (by change f.WF ≤ 5448405; omega) ncap S Az deg onF many agree forced gap).trans b2p24_deg
              ·
                exact (scalar_of_p64_ticket b2p25 80000000000000000 42000 _ _ _ b2p25_q1 (by decide) f lift seed (by change 5448406 ≤ f.WF; omega) (by change f.WF ≤ 5452166; omega) ncap S Az deg onF many agree forced gap).trans b2p25_deg
            ·
              by_cases h_5455758 : f.WF ≤ 5455758
              ·
                exact (scalar_of_p64_ticket b2p26 80000000000000000 42000 _ _ _ b2p26_q1 (by decide) f lift seed (by change 5452167 ≤ f.WF; omega) (by change f.WF ≤ 5455758; omega) ncap S Az deg onF many agree forced gap).trans b2p26_deg
              ·
                exact (scalar_of_p64_ticket b2p27 80000000000000000 42000 _ _ _ b2p27_q1 (by decide) f lift seed (by change 5455759 ≤ f.WF; omega) (by change f.WF ≤ 5459184; omega) ncap S Az deg onF many agree forced gap).trans b2p27_deg
    ·
      by_cases h_5493859 : f.WF ≤ 5493859
      ·
        by_cases h_5479271 : f.WF ≤ 5479271
        ·
          by_cases h_5468589 : f.WF ≤ 5468589
          ·
            by_cases h_5462449 : f.WF ≤ 5462449
            ·
              exact (scalar_of_p64_ticket b2p28 80000000000000000 42000 _ _ _ b2p28_q1 (by decide) f lift seed (by change 5459185 ≤ f.WF; omega) (by change f.WF ≤ 5462449; omega) ncap S Az deg onF many agree forced gap).trans b2p28_deg
            ·
              by_cases h_5465582 : f.WF ≤ 5465582
              ·
                exact (scalar_of_p64_ticket b2p29 80000000000000000 42000 _ _ _ b2p29_q1 (by decide) f lift seed (by change 5462450 ≤ f.WF; omega) (by change f.WF ≤ 5465582; omega) ncap S Az deg onF many agree forced gap).trans b2p29_deg
              ·
                exact (scalar_of_p64_ticket b2p30 80000000000000000 42000 _ _ _ b2p30_q1 (by decide) f lift seed (by change 5465583 ≤ f.WF; omega) (by change f.WF ≤ 5468589; omega) ncap S Az deg onF many agree forced gap).trans b2p30_deg
          ·
            by_cases h_5474169 : f.WF ≤ 5474169
            ·
              by_cases h_5471446 : f.WF ≤ 5471446
              ·
                exact (scalar_of_p64_ticket b2p31 80000000000000000 42000 _ _ _ b2p31_q1 (by decide) f lift seed (by change 5468590 ≤ f.WF; omega) (by change f.WF ≤ 5471446; omega) ncap S Az deg onF many agree forced gap).trans b2p31_deg
              ·
                exact (scalar_of_p64_ticket b2p32 80000000000000000 42000 _ _ _ b2p32_q1 (by decide) f lift seed (by change 5471447 ≤ f.WF; omega) (by change f.WF ≤ 5474169; omega) ncap S Az deg onF many agree forced gap).trans b2p32_deg
            ·
              by_cases h_5476790 : f.WF ≤ 5476790
              ·
                exact (scalar_of_p64_ticket b2p33 80000000000000000 42000 _ _ _ b2p33_q1 (by decide) f lift seed (by change 5474170 ≤ f.WF; omega) (by change f.WF ≤ 5476790; omega) ncap S Az deg onF many agree forced gap).trans b2p33_deg
              ·
                exact (scalar_of_p64_ticket b2p34 80000000000000000 42000 _ _ _ b2p34_q1 (by decide) f lift seed (by change 5476791 ≤ f.WF; omega) (by change f.WF ≤ 5479271; omega) ncap S Az deg onF many agree forced gap).trans b2p34_deg
        ·
          by_cases h_5486121 : f.WF ≤ 5486121
          ·
            by_cases h_5481671 : f.WF ≤ 5481671
            ·
              exact (scalar_of_p64_ticket b2p35 80000000000000000 42000 _ _ _ b2p35_q1 (by decide) f lift seed (by change 5479272 ≤ f.WF; omega) (by change f.WF ≤ 5481671; omega) ncap S Az deg onF many agree forced gap).trans b2p35_deg
            ·
              by_cases h_5483936 : f.WF ≤ 5483936
              ·
                exact (scalar_of_p64_ticket b2p36 80000000000000000 42000 _ _ _ b2p36_q1 (by decide) f lift seed (by change 5481672 ≤ f.WF; omega) (by change f.WF ≤ 5483936; omega) ncap S Az deg onF many agree forced gap).trans b2p36_deg
              ·
                exact (scalar_of_p64_ticket b2p37 80000000000000000 42000 _ _ _ b2p37_q1 (by decide) f lift seed (by change 5483937 ≤ f.WF; omega) (by change f.WF ≤ 5486121; omega) ncap S Az deg onF many agree forced gap).trans b2p37_deg
          ·
            by_cases h_5490178 : f.WF ≤ 5490178
            ·
              by_cases h_5488183 : f.WF ≤ 5488183
              ·
                exact (scalar_of_p64_ticket b2p38 80000000000000000 42000 _ _ _ b2p38_q1 (by decide) f lift seed (by change 5486122 ≤ f.WF; omega) (by change f.WF ≤ 5488183; omega) ncap S Az deg onF many agree forced gap).trans b2p38_deg
              ·
                exact (scalar_of_p64_ticket b2p39 80000000000000000 42000 _ _ _ b2p39_q1 (by decide) f lift seed (by change 5488184 ≤ f.WF; omega) (by change f.WF ≤ 5490178; omega) ncap S Az deg onF many agree forced gap).trans b2p39_deg
            ·
              by_cases h_5492049 : f.WF ≤ 5492049
              ·
                exact (scalar_of_p64_ticket b2p40 80000000000000000 42000 _ _ _ b2p40_q1 (by decide) f lift seed (by change 5490179 ≤ f.WF; omega) (by change f.WF ≤ 5492049; omega) ncap S Az deg onF many agree forced gap).trans b2p40_deg
              ·
                exact (scalar_of_p64_ticket b2p41 80000000000000000 42000 _ _ _ b2p41_q1 (by decide) f lift seed (by change 5492050 ≤ f.WF; omega) (by change f.WF ≤ 5493859; omega) ncap S Az deg onF many agree forced gap).trans b2p41_deg
      ·
        by_cases h_5504266 : f.WF ≤ 5504266
        ·
          by_cases h_5498753 : f.WF ≤ 5498753
          ·
            by_cases h_5495549 : f.WF ≤ 5495549
            ·
              exact (scalar_of_p64_ticket b2p42 80000000000000000 42000 _ _ _ b2p42_q1 (by decide) f lift seed (by change 5493860 ≤ f.WF; omega) (by change f.WF ≤ 5495549; omega) ncap S Az deg onF many agree forced gap).trans b2p42_deg
            ·
              by_cases h_5497184 : f.WF ≤ 5497184
              ·
                exact (scalar_of_p64_ticket b2p43 80000000000000000 42000 _ _ _ b2p43_q1 (by decide) f lift seed (by change 5495550 ≤ f.WF; omega) (by change f.WF ≤ 5497184; omega) ncap S Az deg onF many agree forced gap).trans b2p43_deg
              ·
                exact (scalar_of_p64_ticket b2p44 80000000000000000 42000 _ _ _ b2p44_q1 (by decide) f lift seed (by change 5497185 ≤ f.WF; omega) (by change f.WF ≤ 5498753; omega) ncap S Az deg onF many agree forced gap).trans b2p44_deg
          ·
            by_cases h_5501642 : f.WF ≤ 5501642
            ·
              by_cases h_5500222 : f.WF ≤ 5500222
              ·
                exact (scalar_of_p64_ticket b2p45 80000000000000000 42000 _ _ _ b2p45_q1 (by decide) f lift seed (by change 5498754 ≤ f.WF; omega) (by change f.WF ≤ 5500222; omega) ncap S Az deg onF many agree forced gap).trans b2p45_deg
              ·
                exact (scalar_of_p64_ticket b2p46 80000000000000000 42000 _ _ _ b2p46_q1 (by decide) f lift seed (by change 5500223 ≤ f.WF; omega) (by change f.WF ≤ 5501642; omega) ncap S Az deg onF many agree forced gap).trans b2p46_deg
            ·
              by_cases h_5502999 : f.WF ≤ 5502999
              ·
                exact (scalar_of_p64_ticket b2p47 80000000000000000 42000 _ _ _ b2p47_q1 (by decide) f lift seed (by change 5501643 ≤ f.WF; omega) (by change f.WF ≤ 5502999; omega) ncap S Az deg onF many agree forced gap).trans b2p47_deg
              ·
                exact (scalar_of_p64_ticket b2p48 80000000000000000 42000 _ _ _ b2p48_q1 (by decide) f lift seed (by change 5503000 ≤ f.WF; omega) (by change f.WF ≤ 5504266; omega) ncap S Az deg onF many agree forced gap).trans b2p48_deg
        ·
          by_cases h_5508814 : f.WF ≤ 5508814
          ·
            by_cases h_5506675 : f.WF ≤ 5506675
            ·
              by_cases h_5505491 : f.WF ≤ 5505491
              ·
                exact (scalar_of_p64_ticket b2p49 80000000000000000 42000 _ _ _ b2p49_q1 (by decide) f lift seed (by change 5504267 ≤ f.WF; omega) (by change f.WF ≤ 5505491; omega) ncap S Az deg onF many agree forced gap).trans b2p49_deg
              ·
                exact (scalar_of_p64_ticket b2p50 80000000000000000 42000 _ _ _ b2p50_q1 (by decide) f lift seed (by change 5505492 ≤ f.WF; omega) (by change f.WF ≤ 5506675; omega) ncap S Az deg onF many agree forced gap).trans b2p50_deg
            ·
              by_cases h_5507768 : f.WF ≤ 5507768
              ·
                exact (scalar_of_p64_ticket b2p51 80000000000000000 42000 _ _ _ b2p51_q1 (by decide) f lift seed (by change 5506676 ≤ f.WF; omega) (by change f.WF ≤ 5507768; omega) ncap S Az deg onF many agree forced gap).trans b2p51_deg
              ·
                exact (scalar_of_p64_ticket b2p52 80000000000000000 42000 _ _ _ b2p52_q1 (by decide) f lift seed (by change 5507769 ≤ f.WF; omega) (by change f.WF ≤ 5508814; omega) ncap S Az deg onF many agree forced gap).trans b2p52_deg
          ·
            by_cases h_5510803 : f.WF ≤ 5510803
            ·
              by_cases h_5509825 : f.WF ≤ 5509825
              ·
                exact (scalar_of_p64_ticket b2p53 80000000000000000 42000 _ _ _ b2p53_q1 (by decide) f lift seed (by change 5508815 ≤ f.WF; omega) (by change f.WF ≤ 5509825; omega) ncap S Az deg onF many agree forced gap).trans b2p53_deg
              ·
                exact (scalar_of_p64_ticket b2p54 80000000000000000 42000 _ _ _ b2p54_q1 (by decide) f lift seed (by change 5509826 ≤ f.WF; omega) (by change f.WF ≤ 5510803; omega) ncap S Az deg onF many agree forced gap).trans b2p54_deg
            ·
              by_cases h_5511710 : f.WF ≤ 5511710
              ·
                exact (scalar_of_p64_ticket b2p55 80000000000000000 42000 _ _ _ b2p55_q1 (by decide) f lift seed (by change 5510804 ≤ f.WF; omega) (by change f.WF ≤ 5511710; omega) ncap S Az deg onF many agree forced gap).trans b2p55_deg
              ·
                exact (scalar_of_p64_ticket b2p56 80000000000000000 42000 _ _ _ b2p56_q1 (by decide) f lift seed (by change 5511711 ≤ f.WF; omega) (by change f.WF ≤ 5512561; omega) ncap S Az deg onF many agree forced gap).trans b2p56_deg
  ·
    by_cases h_5525362 : f.WF ≤ 5525362
    ·
      by_cases h_5521114 : f.WF ≤ 5521114
      ·
        by_cases h_5517565 : f.WF ≤ 5517565
        ·
          by_cases h_5514948 : f.WF ≤ 5514948
          ·
            by_cases h_5513384 : f.WF ≤ 5513384
            ·
              exact (scalar_of_p64_ticket b2p57 80000000000000000 42000 _ _ _ b2p57_q1 (by decide) f lift seed (by change 5512562 ≤ f.WF; omega) (by change f.WF ≤ 5513384; omega) ncap S Az deg onF many agree forced gap).trans b2p57_deg
            ·
              by_cases h_5514179 : f.WF ≤ 5514179
              ·
                exact (scalar_of_p64_ticket b2p58 80000000000000000 42000 _ _ _ b2p58_q1 (by decide) f lift seed (by change 5513385 ≤ f.WF; omega) (by change f.WF ≤ 5514179; omega) ncap S Az deg onF many agree forced gap).trans b2p58_deg
              ·
                exact (scalar_of_p64_ticket b2p59 80000000000000000 42000 _ _ _ b2p59_q1 (by decide) f lift seed (by change 5514180 ≤ f.WF; omega) (by change f.WF ≤ 5514948; omega) ncap S Az deg onF many agree forced gap).trans b2p59_deg
          ·
            by_cases h_5516322 : f.WF ≤ 5516322
            ·
              by_cases h_5515667 : f.WF ≤ 5515667
              ·
                exact (scalar_of_p64_ticket b2p60 80000000000000000 42000 _ _ _ b2p60_q1 (by decide) f lift seed (by change 5514949 ≤ f.WF; omega) (by change f.WF ≤ 5515667; omega) ncap S Az deg onF many agree forced gap).trans b2p60_deg
              ·
                exact (scalar_of_p64_ticket b2p61 80000000000000000 42000 _ _ _ b2p61_q1 (by decide) f lift seed (by change 5515668 ≤ f.WF; omega) (by change f.WF ≤ 5516322; omega) ncap S Az deg onF many agree forced gap).trans b2p61_deg
            ·
              by_cases h_5516954 : f.WF ≤ 5516954
              ·
                exact (scalar_of_p64_ticket b2p62 80000000000000000 42000 _ _ _ b2p62_q1 (by decide) f lift seed (by change 5516323 ≤ f.WF; omega) (by change f.WF ≤ 5516954; omega) ncap S Az deg onF many agree forced gap).trans b2p62_deg
              ·
                exact (scalar_of_p64_ticket b2p63 80000000000000000 42000 _ _ _ b2p63_q1 (by decide) f lift seed (by change 5516955 ≤ f.WF; omega) (by change f.WF ≤ 5517565; omega) ncap S Az deg onF many agree forced gap).trans b2p63_deg
        ·
          by_cases h_5519279 : f.WF ≤ 5519279
          ·
            by_cases h_5518156 : f.WF ≤ 5518156
            ·
              exact (scalar_of_p64_ticket b2p64 80000000000000000 42000 _ _ _ b2p64_q1 (by decide) f lift seed (by change 5517566 ≤ f.WF; omega) (by change f.WF ≤ 5518156; omega) ncap S Az deg onF many agree forced gap).trans b2p64_deg
            ·
              by_cases h_5518727 : f.WF ≤ 5518727
              ·
                exact (scalar_of_p64_ticket b2p65 80000000000000000 42000 _ _ _ b2p65_q1 (by decide) f lift seed (by change 5518157 ≤ f.WF; omega) (by change f.WF ≤ 5518727; omega) ncap S Az deg onF many agree forced gap).trans b2p65_deg
              ·
                exact (scalar_of_p64_ticket b2p66 80000000000000000 42000 _ _ _ b2p66_q1 (by decide) f lift seed (by change 5518728 ≤ f.WF; omega) (by change f.WF ≤ 5519279; omega) ncap S Az deg onF many agree forced gap).trans b2p66_deg
          ·
            by_cases h_5520258 : f.WF ≤ 5520258
            ·
              by_cases h_5519791 : f.WF ≤ 5519791
              ·
                exact (scalar_of_p64_ticket b2p67 80000000000000000 42000 _ _ _ b2p67_q1 (by decide) f lift seed (by change 5519280 ≤ f.WF; omega) (by change f.WF ≤ 5519791; omega) ncap S Az deg onF many agree forced gap).trans b2p67_deg
              ·
                exact (scalar_of_p64_ticket b2p68 80000000000000000 42000 _ _ _ b2p68_q1 (by decide) f lift seed (by change 5519792 ≤ f.WF; omega) (by change f.WF ≤ 5520258; omega) ncap S Az deg onF many agree forced gap).trans b2p68_deg
            ·
              by_cases h_5520693 : f.WF ≤ 5520693
              ·
                exact (scalar_of_p64_ticket b2p69 80000000000000000 42000 _ _ _ b2p69_q1 (by decide) f lift seed (by change 5520259 ≤ f.WF; omega) (by change f.WF ≤ 5520693; omega) ncap S Az deg onF many agree forced gap).trans b2p69_deg
              ·
                exact (scalar_of_p64_ticket b2p70 80000000000000000 42000 _ _ _ b2p70_q1 (by decide) f lift seed (by change 5520694 ≤ f.WF; omega) (by change f.WF ≤ 5521114; omega) ncap S Az deg onF many agree forced gap).trans b2p70_deg
      ·
        by_cases h_5523685 : f.WF ≤ 5523685
        ·
          by_cases h_5522293 : f.WF ≤ 5522293
          ·
            by_cases h_5521520 : f.WF ≤ 5521520
            ·
              exact (scalar_of_p64_ticket b2p71 80000000000000000 42000 _ _ _ b2p71_q1 (by decide) f lift seed (by change 5521115 ≤ f.WF; omega) (by change f.WF ≤ 5521520; omega) ncap S Az deg onF many agree forced gap).trans b2p71_deg
            ·
              by_cases h_5521913 : f.WF ≤ 5521913
              ·
                exact (scalar_of_p64_ticket b2p72 80000000000000000 42000 _ _ _ b2p72_q1 (by decide) f lift seed (by change 5521521 ≤ f.WF; omega) (by change f.WF ≤ 5521913; omega) ncap S Az deg onF many agree forced gap).trans b2p72_deg
              ·
                exact (scalar_of_p64_ticket b2p73 80000000000000000 42000 _ _ _ b2p73_q1 (by decide) f lift seed (by change 5521914 ≤ f.WF; omega) (by change f.WF ≤ 5522293; omega) ncap S Az deg onF many agree forced gap).trans b2p73_deg
          ·
            by_cases h_5523015 : f.WF ≤ 5523015
            ·
              by_cases h_5522660 : f.WF ≤ 5522660
              ·
                exact (scalar_of_p64_ticket b2p74 80000000000000000 42000 _ _ _ b2p74_q1 (by decide) f lift seed (by change 5522294 ≤ f.WF; omega) (by change f.WF ≤ 5522660; omega) ncap S Az deg onF many agree forced gap).trans b2p74_deg
              ·
                exact (scalar_of_p64_ticket b2p75 80000000000000000 42000 _ _ _ b2p75_q1 (by decide) f lift seed (by change 5522661 ≤ f.WF; omega) (by change f.WF ≤ 5523015; omega) ncap S Az deg onF many agree forced gap).trans b2p75_deg
            ·
              by_cases h_5523358 : f.WF ≤ 5523358
              ·
                exact (scalar_of_p64_ticket b2p76 80000000000000000 42000 _ _ _ b2p76_q1 (by decide) f lift seed (by change 5523016 ≤ f.WF; omega) (by change f.WF ≤ 5523358; omega) ncap S Az deg onF many agree forced gap).trans b2p76_deg
              ·
                exact (scalar_of_p64_ticket b2p77 80000000000000000 42000 _ _ _ b2p77_q1 (by decide) f lift seed (by change 5523359 ≤ f.WF; omega) (by change f.WF ≤ 5523685; omega) ncap S Az deg onF many agree forced gap).trans b2p77_deg
        ·
          by_cases h_5524503 : f.WF ≤ 5524503
          ·
            by_cases h_5523983 : f.WF ≤ 5523983
            ·
              exact (scalar_of_p64_ticket b2p78 80000000000000000 42000 _ _ _ b2p78_q1 (by decide) f lift seed (by change 5523686 ≤ f.WF; omega) (by change f.WF ≤ 5523983; omega) ncap S Az deg onF many agree forced gap).trans b2p78_deg
            ·
              by_cases h_5524255 : f.WF ≤ 5524255
              ·
                exact (scalar_of_p64_ticket b2p79 80000000000000000 42000 _ _ _ b2p79_q1 (by decide) f lift seed (by change 5523984 ≤ f.WF; omega) (by change f.WF ≤ 5524255; omega) ncap S Az deg onF many agree forced gap).trans b2p79_deg
              ·
                exact (scalar_of_p64_ticket b2p80 80000000000000000 42000 _ _ _ b2p80_q1 (by decide) f lift seed (by change 5524256 ≤ f.WF; omega) (by change f.WF ≤ 5524503; omega) ncap S Az deg onF many agree forced gap).trans b2p80_deg
          ·
            by_cases h_5524947 : f.WF ≤ 5524947
            ·
              by_cases h_5524729 : f.WF ≤ 5524729
              ·
                exact (scalar_of_p64_ticket b2p81 80000000000000000 42000 _ _ _ b2p81_q1 (by decide) f lift seed (by change 5524504 ≤ f.WF; omega) (by change f.WF ≤ 5524729; omega) ncap S Az deg onF many agree forced gap).trans b2p81_deg
              ·
                exact (scalar_of_p64_ticket b2p82 80000000000000000 42000 _ _ _ b2p82_q1 (by decide) f lift seed (by change 5524730 ≤ f.WF; omega) (by change f.WF ≤ 5524947; omega) ncap S Az deg onF many agree forced gap).trans b2p82_deg
            ·
              by_cases h_5525158 : f.WF ≤ 5525158
              ·
                exact (scalar_of_p64_ticket b2p83 80000000000000000 42000 _ _ _ b2p83_q1 (by decide) f lift seed (by change 5524948 ≤ f.WF; omega) (by change f.WF ≤ 5525158; omega) ncap S Az deg onF many agree forced gap).trans b2p83_deg
              ·
                exact (scalar_of_p64_ticket b2p84 80000000000000000 42000 _ _ _ b2p84_q1 (by decide) f lift seed (by change 5525159 ≤ f.WF; omega) (by change f.WF ≤ 5525362; omega) ncap S Az deg onF many agree forced gap).trans b2p84_deg
    ·
      by_cases h_5527593 : f.WF ≤ 5527593
      ·
        by_cases h_5526610 : f.WF ≤ 5526610
        ·
          by_cases h_5525933 : f.WF ≤ 5525933
          ·
            by_cases h_5525559 : f.WF ≤ 5525559
            ·
              exact (scalar_of_p64_ticket b2p85 80000000000000000 42000 _ _ _ b2p85_q1 (by decide) f lift seed (by change 5525363 ≤ f.WF; omega) (by change f.WF ≤ 5525559; omega) ncap S Az deg onF many agree forced gap).trans b2p85_deg
            ·
              by_cases h_5525749 : f.WF ≤ 5525749
              ·
                exact (scalar_of_p64_ticket b2p86 80000000000000000 42000 _ _ _ b2p86_q1 (by decide) f lift seed (by change 5525560 ≤ f.WF; omega) (by change f.WF ≤ 5525749; omega) ncap S Az deg onF many agree forced gap).trans b2p86_deg
              ·
                exact (scalar_of_p64_ticket b2p87 80000000000000000 42000 _ _ _ b2p87_q1 (by decide) f lift seed (by change 5525750 ≤ f.WF; omega) (by change f.WF ≤ 5525933; omega) ncap S Az deg onF many agree forced gap).trans b2p87_deg
          ·
            by_cases h_5526283 : f.WF ≤ 5526283
            ·
              by_cases h_5526111 : f.WF ≤ 5526111
              ·
                exact (scalar_of_p64_ticket b2p88 80000000000000000 42000 _ _ _ b2p88_q1 (by decide) f lift seed (by change 5525934 ≤ f.WF; omega) (by change f.WF ≤ 5526111; omega) ncap S Az deg onF many agree forced gap).trans b2p88_deg
              ·
                exact (scalar_of_p64_ticket b2p89 80000000000000000 42000 _ _ _ b2p89_q1 (by decide) f lift seed (by change 5526112 ≤ f.WF; omega) (by change f.WF ≤ 5526283; omega) ncap S Az deg onF many agree forced gap).trans b2p89_deg
            ·
              by_cases h_5526449 : f.WF ≤ 5526449
              ·
                exact (scalar_of_p64_ticket b2p90 80000000000000000 42000 _ _ _ b2p90_q1 (by decide) f lift seed (by change 5526284 ≤ f.WF; omega) (by change f.WF ≤ 5526449; omega) ncap S Az deg onF many agree forced gap).trans b2p90_deg
              ·
                exact (scalar_of_p64_ticket b2p91 80000000000000000 42000 _ _ _ b2p91_q1 (by decide) f lift seed (by change 5526450 ≤ f.WF; omega) (by change f.WF ≤ 5526610; omega) ncap S Az deg onF many agree forced gap).trans b2p91_deg
        ·
          by_cases h_5527060 : f.WF ≤ 5527060
          ·
            by_cases h_5526765 : f.WF ≤ 5526765
            ·
              exact (scalar_of_p64_ticket b2p92 80000000000000000 42000 _ _ _ b2p92_q1 (by decide) f lift seed (by change 5526611 ≤ f.WF; omega) (by change f.WF ≤ 5526765; omega) ncap S Az deg onF many agree forced gap).trans b2p92_deg
            ·
              by_cases h_5526915 : f.WF ≤ 5526915
              ·
                exact (scalar_of_p64_ticket b2p93 80000000000000000 42000 _ _ _ b2p93_q1 (by decide) f lift seed (by change 5526766 ≤ f.WF; omega) (by change f.WF ≤ 5526915; omega) ncap S Az deg onF many agree forced gap).trans b2p93_deg
              ·
                exact (scalar_of_p64_ticket b2p94 80000000000000000 42000 _ _ _ b2p94_q1 (by decide) f lift seed (by change 5526916 ≤ f.WF; omega) (by change f.WF ≤ 5527060; omega) ncap S Az deg onF many agree forced gap).trans b2p94_deg
          ·
            by_cases h_5527335 : f.WF ≤ 5527335
            ·
              by_cases h_5527200 : f.WF ≤ 5527200
              ·
                exact (scalar_of_p64_ticket b2p95 80000000000000000 42000 _ _ _ b2p95_q1 (by decide) f lift seed (by change 5527061 ≤ f.WF; omega) (by change f.WF ≤ 5527200; omega) ncap S Az deg onF many agree forced gap).trans b2p95_deg
              ·
                exact (scalar_of_p64_ticket b2p96 80000000000000000 42000 _ _ _ b2p96_q1 (by decide) f lift seed (by change 5527201 ≤ f.WF; omega) (by change f.WF ≤ 5527335; omega) ncap S Az deg onF many agree forced gap).trans b2p96_deg
            ·
              by_cases h_5527466 : f.WF ≤ 5527466
              ·
                exact (scalar_of_p64_ticket b2p97 80000000000000000 42000 _ _ _ b2p97_q1 (by decide) f lift seed (by change 5527336 ≤ f.WF; omega) (by change f.WF ≤ 5527466; omega) ncap S Az deg onF many agree forced gap).trans b2p97_deg
              ·
                exact (scalar_of_p64_ticket b2p98 80000000000000000 42000 _ _ _ b2p98_q1 (by decide) f lift seed (by change 5527467 ≤ f.WF; omega) (by change f.WF ≤ 5527593; omega) ncap S Az deg onF many agree forced gap).trans b2p98_deg
      ·
        by_cases h_5530761 : f.WF ≤ 5530761
        ·
          by_cases h_5528126 : f.WF ≤ 5528126
          ·
            by_cases h_5527715 : f.WF ≤ 5527715
            ·
              exact (scalar_of_p64_ticket b2p99 80000000000000000 42000 _ _ _ b2p99_q1 (by decide) f lift seed (by change 5527594 ≤ f.WF; omega) (by change f.WF ≤ 5527715; omega) ncap S Az deg onF many agree forced gap).trans b2p99_deg
            ·
              by_cases h_5527883 : f.WF ≤ 5527883
              ·
                exact (scalar_of_p64_ticket b2p100 80000000000000000 42000 _ _ _ b2p100_q1 (by decide) f lift seed (by change 5527716 ≤ f.WF; omega) (by change f.WF ≤ 5527883; omega) ncap S Az deg onF many agree forced gap).trans b2p100_deg
              ·
                exact (scalar_of_p64_ticket b2p101 80000000000000000 42000 _ _ _ b2p101_q1 (by decide) f lift seed (by change 5527884 ≤ f.WF; omega) (by change f.WF ≤ 5528126; omega) ncap S Az deg onF many agree forced gap).trans b2p101_deg
          ·
            by_cases h_5528981 : f.WF ≤ 5528981
            ·
              by_cases h_5528476 : f.WF ≤ 5528476
              ·
                exact (scalar_of_p64_ticket b2p102 80000000000000000 42000 _ _ _ b2p102_q1 (by decide) f lift seed (by change 5528127 ≤ f.WF; omega) (by change f.WF ≤ 5528476; omega) ncap S Az deg onF many agree forced gap).trans b2p102_deg
              ·
                exact (scalar_of_p64_ticket b2p103 80000000000000000 42000 _ _ _ b2p103_q1 (by decide) f lift seed (by change 5528477 ≤ f.WF; omega) (by change f.WF ≤ 5528981; omega) ncap S Az deg onF many agree forced gap).trans b2p103_deg
            ·
              by_cases h_5529710 : f.WF ≤ 5529710
              ·
                exact (scalar_of_p64_ticket b2p104 80000000000000000 42000 _ _ _ b2p104_q1 (by decide) f lift seed (by change 5528982 ≤ f.WF; omega) (by change f.WF ≤ 5529710; omega) ncap S Az deg onF many agree forced gap).trans b2p104_deg
              ·
                exact (scalar_of_p64_ticket b2p105 80000000000000000 42000 _ _ _ b2p105_q1 (by decide) f lift seed (by change 5529711 ≤ f.WF; omega) (by change f.WF ≤ 5530761; omega) ncap S Az deg onF many agree forced gap).trans b2p105_deg
        ·
          by_cases h_5542170 : f.WF ≤ 5542170
          ·
            by_cases h_5534464 : f.WF ≤ 5534464
            ·
              by_cases h_5532277 : f.WF ≤ 5532277
              ·
                exact (scalar_of_p64_ticket b2p106 80000000000000000 42000 _ _ _ b2p106_q1 (by decide) f lift seed (by change 5530762 ≤ f.WF; omega) (by change f.WF ≤ 5532277; omega) ncap S Az deg onF many agree forced gap).trans b2p106_deg
              ·
                exact (scalar_of_p64_ticket b2p107 80000000000000000 42000 _ _ _ b2p107_q1 (by decide) f lift seed (by change 5532278 ≤ f.WF; omega) (by change f.WF ≤ 5534464; omega) ncap S Az deg onF many agree forced gap).trans b2p107_deg
            ·
              by_cases h_5537619 : f.WF ≤ 5537619
              ·
                exact (scalar_of_p64_ticket b2p108 80000000000000000 42000 _ _ _ b2p108_q1 (by decide) f lift seed (by change 5534465 ≤ f.WF; omega) (by change f.WF ≤ 5537619; omega) ncap S Az deg onF many agree forced gap).trans b2p108_deg
              ·
                exact (scalar_of_p64_ticket b2p109 80000000000000000 42000 _ _ _ b2p109_q1 (by decide) f lift seed (by change 5537620 ≤ f.WF; omega) (by change f.WF ≤ 5542170; omega) ncap S Az deg onF many agree forced gap).trans b2p109_deg
          ·
            by_cases h_5558200 : f.WF ≤ 5558200
            ·
              by_cases h_5548734 : f.WF ≤ 5548734
              ·
                exact (scalar_of_p64_ticket b2p110 80000000000000000 42000 _ _ _ b2p110_q1 (by decide) f lift seed (by change 5542171 ≤ f.WF; omega) (by change f.WF ≤ 5548734; omega) ncap S Az deg onF many agree forced gap).trans b2p110_deg
              ·
                exact (scalar_of_p64_ticket b2p111 80000000000000000 42000 _ _ _ b2p111_q1 (by decide) f lift seed (by change 5548735 ≤ f.WF; omega) (by change f.WF ≤ 5558200; omega) ncap S Az deg onF many agree forced gap).trans b2p111_deg
            ·
              by_cases h_5571852 : f.WF ≤ 5571852
              ·
                exact (scalar_of_p64_ticket b2p112 80000000000000000 42000 _ _ _ b2p112_q1 (by decide) f lift seed (by change 5558201 ≤ f.WF; omega) (by change f.WF ≤ 5571852; omega) ncap S Az deg onF many agree forced gap).trans b2p112_deg
              ·
                exact (scalar_of_p64_ticket b2p113 80000000000000000 42000 _ _ _ b2p113_q1 (by decide) f lift seed (by change 5571853 ≤ f.WF; omega) (by change f.WF ≤ 5872020; omega) ncap S Az deg onF many agree forced gap).trans b2p113_deg

end Band2_35000
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
