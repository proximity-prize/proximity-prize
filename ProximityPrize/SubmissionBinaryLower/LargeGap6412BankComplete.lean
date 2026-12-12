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
    (low : 5242874≤f.WF) (high : f.WF≤5405000)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤23717)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481466≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤499990000000000000*q := by
  by_cases h_5402116 : f.WF ≤ 5402116
  ·
    by_cases h_5382347 : f.WF ≤ 5382347
    ·
      by_cases h_5339737 : f.WF ≤ 5339737
      ·
        by_cases h_5301569 : f.WF ≤ 5301569
        ·
          by_cases h_5275291 : f.WF ≤ 5275291
          ·
            by_cases h_5259920 : f.WF ≤ 5259920
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan0 499990000000000000 _ _ gapPlan0_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259920; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan0 999980000000000000 _ _ gapPlan0_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259920; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan1 499990000000000000 _ _ gapPlan1_q1 f seed (by change 5259921≤f.WF; omega) (by change f.WF≤5275291; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan1 999980000000000000 _ _ gapPlan1_q2 f seed (by change 5259921≤f.WF; omega) (by change f.WF≤5275291; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5289127 : f.WF ≤ 5289127
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan2 499990000000000000 _ _ gapPlan2_q1 f seed (by change 5275292≤f.WF; omega) (by change f.WF≤5289127; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan2 999980000000000000 _ _ gapPlan2_q2 f seed (by change 5275292≤f.WF; omega) (by change f.WF≤5289127; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan3 499990000000000000 _ _ gapPlan3_q1 f seed (by change 5289128≤f.WF; omega) (by change f.WF≤5301569; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan3 999980000000000000 _ _ gapPlan3_q2 f seed (by change 5289128≤f.WF; omega) (by change f.WF≤5301569; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5322750 : f.WF ≤ 5322750
          ·
            by_cases h_5312739 : f.WF ≤ 5312739
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan4 499990000000000000 _ _ gapPlan4_q1 f seed (by change 5301570≤f.WF; omega) (by change f.WF≤5312739; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan4 999980000000000000 _ _ gapPlan4_q2 f seed (by change 5301570≤f.WF; omega) (by change f.WF≤5312739; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan5 499990000000000000 _ _ gapPlan5_q1 f seed (by change 5312740≤f.WF; omega) (by change f.WF≤5322750; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan5 999980000000000000 _ _ gapPlan5_q2 f seed (by change 5312740≤f.WF; omega) (by change f.WF≤5322750; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5331715 : f.WF ≤ 5331715
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan6 499990000000000000 _ _ gapPlan6_q1 f seed (by change 5322751≤f.WF; omega) (by change f.WF≤5331715; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan6 999980000000000000 _ _ gapPlan6_q2 f seed (by change 5322751≤f.WF; omega) (by change f.WF≤5331715; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan7 499990000000000000 _ _ gapPlan7_q1 f seed (by change 5331716≤f.WF; omega) (by change f.WF≤5339737; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan7 999980000000000000 _ _ gapPlan7_q2 f seed (by change 5331716≤f.WF; omega) (by change f.WF≤5339737; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5364098 : f.WF ≤ 5364098
        ·
          by_cases h_5353303 : f.WF ≤ 5353303
          ·
            by_cases h_5346902 : f.WF ≤ 5346902
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan8 499990000000000000 _ _ gapPlan8_q1 f seed (by change 5339738≤f.WF; omega) (by change f.WF≤5346902; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan8 999980000000000000 _ _ gapPlan8_q2 f seed (by change 5339738≤f.WF; omega) (by change f.WF≤5346902; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan9 499990000000000000 _ _ gapPlan9_q1 f seed (by change 5346903≤f.WF; omega) (by change f.WF≤5353303; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan9 999980000000000000 _ _ gapPlan9_q2 f seed (by change 5346903≤f.WF; omega) (by change f.WF≤5353303; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5359019 : f.WF ≤ 5359019
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan10 499990000000000000 _ _ gapPlan10_q1 f seed (by change 5353304≤f.WF; omega) (by change f.WF≤5359019; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan10 999980000000000000 _ _ gapPlan10_q2 f seed (by change 5353304≤f.WF; omega) (by change f.WF≤5359019; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan11 499990000000000000 _ _ gapPlan11_q1 f seed (by change 5359020≤f.WF; omega) (by change f.WF≤5364098; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan11 999980000000000000 _ _ gapPlan11_q2 f seed (by change 5359020≤f.WF; omega) (by change f.WF≤5364098; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5372679 : f.WF ≤ 5372679
          ·
            by_cases h_5368634 : f.WF ≤ 5368634
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan12 499990000000000000 _ _ gapPlan12_q1 f seed (by change 5364099≤f.WF; omega) (by change f.WF≤5368634; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan12 999980000000000000 _ _ gapPlan12_q2 f seed (by change 5364099≤f.WF; omega) (by change f.WF≤5368634; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan13 499990000000000000 _ _ gapPlan13_q1 f seed (by change 5368635≤f.WF; omega) (by change f.WF≤5372679; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan13 999980000000000000 _ _ gapPlan13_q2 f seed (by change 5368635≤f.WF; omega) (by change f.WF≤5372679; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5376285 : f.WF ≤ 5376285
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan14 499990000000000000 _ _ gapPlan14_q1 f seed (by change 5372680≤f.WF; omega) (by change f.WF≤5376285; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan14 999980000000000000 _ _ gapPlan14_q2 f seed (by change 5372680≤f.WF; omega) (by change f.WF≤5376285; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5379494 : f.WF ≤ 5379494
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan15 499990000000000000 _ _ gapPlan15_q1 f seed (by change 5376286≤f.WF; omega) (by change f.WF≤5379494; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan15 999980000000000000 _ _ gapPlan15_q2 f seed (by change 5376286≤f.WF; omega) (by change f.WF≤5379494; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan16 499990000000000000 _ _ gapPlan16_q1 f seed (by change 5379495≤f.WF; omega) (by change f.WF≤5382347; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan16 999980000000000000 _ _ gapPlan16_q2 f seed (by change 5379495≤f.WF; omega) (by change f.WF≤5382347; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5396342 : f.WF ≤ 5396342
      ·
        by_cases h_5390962 : f.WF ≤ 5390962
        ·
          by_cases h_5387164 : f.WF ≤ 5387164
          ·
            by_cases h_5384899 : f.WF ≤ 5384899
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan17 499990000000000000 _ _ gapPlan17_q1 f seed (by change 5382348≤f.WF; omega) (by change f.WF≤5384899; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan17 999980000000000000 _ _ gapPlan17_q2 f seed (by change 5382348≤f.WF; omega) (by change f.WF≤5384899; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan18 499990000000000000 _ _ gapPlan18_q1 f seed (by change 5384900≤f.WF; omega) (by change f.WF≤5387164; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan18 999980000000000000 _ _ gapPlan18_q2 f seed (by change 5384900≤f.WF; omega) (by change f.WF≤5387164; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5389173 : f.WF ≤ 5389173
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan19 499990000000000000 _ _ gapPlan19_q1 f seed (by change 5387165≤f.WF; omega) (by change f.WF≤5389173; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan19 999980000000000000 _ _ gapPlan19_q2 f seed (by change 5387165≤f.WF; omega) (by change f.WF≤5389173; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan20 499990000000000000 _ _ gapPlan20_q1 f seed (by change 5389174≤f.WF; omega) (by change f.WF≤5390962; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan20 999980000000000000 _ _ gapPlan20_q2 f seed (by change 5389174≤f.WF; omega) (by change f.WF≤5390962; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5393967 : f.WF ≤ 5393967
          ·
            by_cases h_5392564 : f.WF ≤ 5392564
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan21 499990000000000000 _ _ gapPlan21_q1 f seed (by change 5390963≤f.WF; omega) (by change f.WF≤5392564; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan21 999980000000000000 _ _ gapPlan21_q2 f seed (by change 5390963≤f.WF; omega) (by change f.WF≤5392564; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan22 499990000000000000 _ _ gapPlan22_q1 f seed (by change 5392565≤f.WF; omega) (by change f.WF≤5393967; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan22 999980000000000000 _ _ gapPlan22_q2 f seed (by change 5392565≤f.WF; omega) (by change f.WF≤5393967; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5395223 : f.WF ≤ 5395223
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan23 499990000000000000 _ _ gapPlan23_q1 f seed (by change 5393968≤f.WF; omega) (by change f.WF≤5395223; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan23 999980000000000000 _ _ gapPlan23_q2 f seed (by change 5393968≤f.WF; omega) (by change f.WF≤5395223; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan24 499990000000000000 _ _ gapPlan24_q1 f seed (by change 5395224≤f.WF; omega) (by change f.WF≤5396342; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan24 999980000000000000 _ _ gapPlan24_q2 f seed (by change 5395224≤f.WF; omega) (by change f.WF≤5396342; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5399686 : f.WF ≤ 5399686
        ·
          by_cases h_5398196 : f.WF ≤ 5398196
          ·
            by_cases h_5397323 : f.WF ≤ 5397323
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan25 499990000000000000 _ _ gapPlan25_q1 f seed (by change 5396343≤f.WF; omega) (by change f.WF≤5397323; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan25 999980000000000000 _ _ gapPlan25_q2 f seed (by change 5396343≤f.WF; omega) (by change f.WF≤5397323; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan26 499990000000000000 _ _ gapPlan26_q1 f seed (by change 5397324≤f.WF; omega) (by change f.WF≤5398196; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan26 999980000000000000 _ _ gapPlan26_q2 f seed (by change 5397324≤f.WF; omega) (by change f.WF≤5398196; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5398981 : f.WF ≤ 5398981
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan27 499990000000000000 _ _ gapPlan27_q1 f seed (by change 5398197≤f.WF; omega) (by change f.WF≤5398981; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan27 999980000000000000 _ _ gapPlan27_q2 f seed (by change 5398197≤f.WF; omega) (by change f.WF≤5398981; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan28 499990000000000000 _ _ gapPlan28_q1 f seed (by change 5398982≤f.WF; omega) (by change f.WF≤5399686; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan28 999980000000000000 _ _ gapPlan28_q2 f seed (by change 5398982≤f.WF; omega) (by change f.WF≤5399686; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5400835 : f.WF ≤ 5400835
          ·
            by_cases h_5400308 : f.WF ≤ 5400308
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan29 499990000000000000 _ _ gapPlan29_q1 f seed (by change 5399687≤f.WF; omega) (by change f.WF≤5400308; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan29 999980000000000000 _ _ gapPlan29_q2 f seed (by change 5399687≤f.WF; omega) (by change f.WF≤5400308; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan30 499990000000000000 _ _ gapPlan30_q1 f seed (by change 5400309≤f.WF; omega) (by change f.WF≤5400835; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan30 999980000000000000 _ _ gapPlan30_q2 f seed (by change 5400309≤f.WF; omega) (by change f.WF≤5400835; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5401309 : f.WF ≤ 5401309
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan31 499990000000000000 _ _ gapPlan31_q1 f seed (by change 5400836≤f.WF; omega) (by change f.WF≤5401309; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan31 999980000000000000 _ _ gapPlan31_q2 f seed (by change 5400836≤f.WF; omega) (by change f.WF≤5401309; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5401734 : f.WF ≤ 5401734
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan32 499990000000000000 _ _ gapPlan32_q1 f seed (by change 5401310≤f.WF; omega) (by change f.WF≤5401734; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan32 999980000000000000 _ _ gapPlan32_q2 f seed (by change 5401310≤f.WF; omega) (by change f.WF≤5401734; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan33 499990000000000000 _ _ gapPlan33_q1 f seed (by change 5401735≤f.WF; omega) (by change f.WF≤5402116; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan33 999980000000000000 _ _ gapPlan33_q2 f seed (by change 5401735≤f.WF; omega) (by change f.WF≤5402116; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5404665 : f.WF ≤ 5404665
    ·
      by_cases h_5404012 : f.WF ≤ 5404012
      ·
        by_cases h_5403295 : f.WF ≤ 5403295
        ·
          by_cases h_5402769 : f.WF ≤ 5402769
          ·
            by_cases h_5402460 : f.WF ≤ 5402460
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan34 499990000000000000 _ _ gapPlan34_q1 f seed (by change 5402117≤f.WF; omega) (by change f.WF≤5402460; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan34 999980000000000000 _ _ gapPlan34_q2 f seed (by change 5402117≤f.WF; omega) (by change f.WF≤5402460; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan35 499990000000000000 _ _ gapPlan35_q1 f seed (by change 5402461≤f.WF; omega) (by change f.WF≤5402769; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan35 999980000000000000 _ _ gapPlan35_q2 f seed (by change 5402461≤f.WF; omega) (by change f.WF≤5402769; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5403046 : f.WF ≤ 5403046
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan36 499990000000000000 _ _ gapPlan36_q1 f seed (by change 5402770≤f.WF; omega) (by change f.WF≤5403046; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan36 999980000000000000 _ _ gapPlan36_q2 f seed (by change 5402770≤f.WF; omega) (by change f.WF≤5403046; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan37 499990000000000000 _ _ gapPlan37_q1 f seed (by change 5403047≤f.WF; omega) (by change f.WF≤5403295; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan37 999980000000000000 _ _ gapPlan37_q2 f seed (by change 5403047≤f.WF; omega) (by change f.WF≤5403295; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5403708 : f.WF ≤ 5403708
          ·
            by_cases h_5403515 : f.WF ≤ 5403515
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan38 499990000000000000 _ _ gapPlan38_q1 f seed (by change 5403296≤f.WF; omega) (by change f.WF≤5403515; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan38 999980000000000000 _ _ gapPlan38_q2 f seed (by change 5403296≤f.WF; omega) (by change f.WF≤5403515; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan39 499990000000000000 _ _ gapPlan39_q1 f seed (by change 5403516≤f.WF; omega) (by change f.WF≤5403708; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan39 999980000000000000 _ _ gapPlan39_q2 f seed (by change 5403516≤f.WF; omega) (by change f.WF≤5403708; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5403874 : f.WF ≤ 5403874
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan40 499990000000000000 _ _ gapPlan40_q1 f seed (by change 5403709≤f.WF; omega) (by change f.WF≤5403874; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan40 999980000000000000 _ _ gapPlan40_q2 f seed (by change 5403709≤f.WF; omega) (by change f.WF≤5403874; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan41 499990000000000000 _ _ gapPlan41_q1 f seed (by change 5403875≤f.WF; omega) (by change f.WF≤5404012; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan41 999980000000000000 _ _ gapPlan41_q2 f seed (by change 5403875≤f.WF; omega) (by change f.WF≤5404012; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5404384 : f.WF ≤ 5404384
        ·
          by_cases h_5404223 : f.WF ≤ 5404223
          ·
            by_cases h_5404127 : f.WF ≤ 5404127
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan42 499990000000000000 _ _ gapPlan42_q1 f seed (by change 5404013≤f.WF; omega) (by change f.WF≤5404127; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan42 999980000000000000 _ _ gapPlan42_q2 f seed (by change 5404013≤f.WF; omega) (by change f.WF≤5404127; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan43 499990000000000000 _ _ gapPlan43_q1 f seed (by change 5404128≤f.WF; omega) (by change f.WF≤5404223; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan43 999980000000000000 _ _ gapPlan43_q2 f seed (by change 5404128≤f.WF; omega) (by change f.WF≤5404223; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5404308 : f.WF ≤ 5404308
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan44 499990000000000000 _ _ gapPlan44_q1 f seed (by change 5404224≤f.WF; omega) (by change f.WF≤5404308; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan44 999980000000000000 _ _ gapPlan44_q2 f seed (by change 5404224≤f.WF; omega) (by change f.WF≤5404308; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan45 499990000000000000 _ _ gapPlan45_q1 f seed (by change 5404309≤f.WF; omega) (by change f.WF≤5404384; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan45 999980000000000000 _ _ gapPlan45_q2 f seed (by change 5404309≤f.WF; omega) (by change f.WF≤5404384; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5404515 : f.WF ≤ 5404515
          ·
            by_cases h_5404453 : f.WF ≤ 5404453
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan46 499990000000000000 _ _ gapPlan46_q1 f seed (by change 5404385≤f.WF; omega) (by change f.WF≤5404453; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan46 999980000000000000 _ _ gapPlan46_q2 f seed (by change 5404385≤f.WF; omega) (by change f.WF≤5404453; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan47 499990000000000000 _ _ gapPlan47_q1 f seed (by change 5404454≤f.WF; omega) (by change f.WF≤5404515; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan47 999980000000000000 _ _ gapPlan47_q2 f seed (by change 5404454≤f.WF; omega) (by change f.WF≤5404515; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5404570 : f.WF ≤ 5404570
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan48 499990000000000000 _ _ gapPlan48_q1 f seed (by change 5404516≤f.WF; omega) (by change f.WF≤5404570; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan48 999980000000000000 _ _ gapPlan48_q2 f seed (by change 5404516≤f.WF; omega) (by change f.WF≤5404570; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5404620 : f.WF ≤ 5404620
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan49 499990000000000000 _ _ gapPlan49_q1 f seed (by change 5404571≤f.WF; omega) (by change f.WF≤5404620; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan49 999980000000000000 _ _ gapPlan49_q2 f seed (by change 5404571≤f.WF; omega) (by change f.WF≤5404620; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan50 499990000000000000 _ _ gapPlan50_q1 f seed (by change 5404621≤f.WF; omega) (by change f.WF≤5404665; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan50 999980000000000000 _ _ gapPlan50_q2 f seed (by change 5404621≤f.WF; omega) (by change f.WF≤5404665; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5404908 : f.WF ≤ 5404908
      ·
        by_cases h_5404802 : f.WF ≤ 5404802
        ·
          by_cases h_5404741 : f.WF ≤ 5404741
          ·
            by_cases h_5404705 : f.WF ≤ 5404705
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan51 499990000000000000 _ _ gapPlan51_q1 f seed (by change 5404666≤f.WF; omega) (by change f.WF≤5404705; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan51 999980000000000000 _ _ gapPlan51_q2 f seed (by change 5404666≤f.WF; omega) (by change f.WF≤5404705; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan52 499990000000000000 _ _ gapPlan52_q1 f seed (by change 5404706≤f.WF; omega) (by change f.WF≤5404741; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan52 999980000000000000 _ _ gapPlan52_q2 f seed (by change 5404706≤f.WF; omega) (by change f.WF≤5404741; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5404773 : f.WF ≤ 5404773
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan53 499990000000000000 _ _ gapPlan53_q1 f seed (by change 5404742≤f.WF; omega) (by change f.WF≤5404773; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan53 999980000000000000 _ _ gapPlan53_q2 f seed (by change 5404742≤f.WF; omega) (by change f.WF≤5404773; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan54 499990000000000000 _ _ gapPlan54_q1 f seed (by change 5404774≤f.WF; omega) (by change f.WF≤5404802; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan54 999980000000000000 _ _ gapPlan54_q2 f seed (by change 5404774≤f.WF; omega) (by change f.WF≤5404802; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5404851 : f.WF ≤ 5404851
          ·
            by_cases h_5404828 : f.WF ≤ 5404828
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan55 499990000000000000 _ _ gapPlan55_q1 f seed (by change 5404803≤f.WF; omega) (by change f.WF≤5404828; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan55 999980000000000000 _ _ gapPlan55_q2 f seed (by change 5404803≤f.WF; omega) (by change f.WF≤5404828; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan56 499990000000000000 _ _ gapPlan56_q1 f seed (by change 5404829≤f.WF; omega) (by change f.WF≤5404851; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan56 999980000000000000 _ _ gapPlan56_q2 f seed (by change 5404829≤f.WF; omega) (by change f.WF≤5404851; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5404872 : f.WF ≤ 5404872
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan57 499990000000000000 _ _ gapPlan57_q1 f seed (by change 5404852≤f.WF; omega) (by change f.WF≤5404872; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan57 999980000000000000 _ _ gapPlan57_q2 f seed (by change 5404852≤f.WF; omega) (by change f.WF≤5404872; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5404891 : f.WF ≤ 5404891
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan58 499990000000000000 _ _ gapPlan58_q1 f seed (by change 5404873≤f.WF; omega) (by change f.WF≤5404891; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan58 999980000000000000 _ _ gapPlan58_q2 f seed (by change 5404873≤f.WF; omega) (by change f.WF≤5404891; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan59 499990000000000000 _ _ gapPlan59_q1 f seed (by change 5404892≤f.WF; omega) (by change f.WF≤5404908; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan59 999980000000000000 _ _ gapPlan59_q2 f seed (by change 5404892≤f.WF; omega) (by change f.WF≤5404908; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5404960 : f.WF ≤ 5404960
        ·
          by_cases h_5404937 : f.WF ≤ 5404937
          ·
            by_cases h_5404923 : f.WF ≤ 5404923
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan60 499990000000000000 _ _ gapPlan60_q1 f seed (by change 5404909≤f.WF; omega) (by change f.WF≤5404923; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan60 999980000000000000 _ _ gapPlan60_q2 f seed (by change 5404909≤f.WF; omega) (by change f.WF≤5404923; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan61 499990000000000000 _ _ gapPlan61_q1 f seed (by change 5404924≤f.WF; omega) (by change f.WF≤5404937; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan61 999980000000000000 _ _ gapPlan61_q2 f seed (by change 5404924≤f.WF; omega) (by change f.WF≤5404937; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5404949 : f.WF ≤ 5404949
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan62 499990000000000000 _ _ gapPlan62_q1 f seed (by change 5404938≤f.WF; omega) (by change f.WF≤5404949; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan62 999980000000000000 _ _ gapPlan62_q2 f seed (by change 5404938≤f.WF; omega) (by change f.WF≤5404949; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan63 499990000000000000 _ _ gapPlan63_q1 f seed (by change 5404950≤f.WF; omega) (by change f.WF≤5404960; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan63 999980000000000000 _ _ gapPlan63_q2 f seed (by change 5404950≤f.WF; omega) (by change f.WF≤5404960; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5404979 : f.WF ≤ 5404979
          ·
            by_cases h_5404970 : f.WF ≤ 5404970
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan64 499990000000000000 _ _ gapPlan64_q1 f seed (by change 5404961≤f.WF; omega) (by change f.WF≤5404970; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan64 999980000000000000 _ _ gapPlan64_q2 f seed (by change 5404961≤f.WF; omega) (by change f.WF≤5404970; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan65 499990000000000000 _ _ gapPlan65_q1 f seed (by change 5404971≤f.WF; omega) (by change f.WF≤5404979; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan65 999980000000000000 _ _ gapPlan65_q2 f seed (by change 5404971≤f.WF; omega) (by change f.WF≤5404979; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5404987 : f.WF ≤ 5404987
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan66 499990000000000000 _ _ gapPlan66_q1 f seed (by change 5404980≤f.WF; omega) (by change f.WF≤5404987; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan66 999980000000000000 _ _ gapPlan66_q2 f seed (by change 5404980≤f.WF; omega) (by change f.WF≤5404987; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h_5404994 : f.WF ≤ 5404994
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan67 499990000000000000 _ _ gapPlan67_q1 f seed (by change 5404988≤f.WF; omega) (by change f.WF≤5404994; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan67 999980000000000000 _ _ gapPlan67_q2 f seed (by change 5404988≤f.WF; omega) (by change f.WF≤5404994; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) gapPlan68 499990000000000000 _ _ gapPlan68_q1 f seed (by change 5404995≤f.WF; omega) (by change f.WF≤5405000; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan68 999980000000000000 _ _ gapPlan68_q2 f seed (by change 5404995≤f.WF; omega) (by change f.WF≤5405000; omega) ncap S P Az deg onF many agree bad forced gap

theorem band1OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5405000)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 23717)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481466 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases h_5402116 : f.WF ≤ 5402116
  ·
    by_cases h_5382347 : f.WF ≤ 5382347
    ·
      by_cases h_5339737 : f.WF ≤ 5339737
      ·
        by_cases h_5301569 : f.WF ≤ 5301569
        ·
          by_cases h_5275291 : f.WF ≤ 5275291
          ·
            by_cases h_5259920 : f.WF ≤ 5259920
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan0 _ _ gapPlan0_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259920; omega) ncap S Az deg onF many agree forced gap).trans gapPlan0_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan1 _ _ gapPlan1_q1 (by decide) f lift seed (by change 5259921≤f.WF; omega) (by change f.WF≤5275291; omega) ncap S Az deg onF many agree forced gap).trans gapPlan1_deg
          ·
            by_cases h_5289127 : f.WF ≤ 5289127
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan2 _ _ gapPlan2_q1 (by decide) f lift seed (by change 5275292≤f.WF; omega) (by change f.WF≤5289127; omega) ncap S Az deg onF many agree forced gap).trans gapPlan2_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan3 _ _ gapPlan3_q1 (by decide) f lift seed (by change 5289128≤f.WF; omega) (by change f.WF≤5301569; omega) ncap S Az deg onF many agree forced gap).trans gapPlan3_deg
        ·
          by_cases h_5322750 : f.WF ≤ 5322750
          ·
            by_cases h_5312739 : f.WF ≤ 5312739
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan4 _ _ gapPlan4_q1 (by decide) f lift seed (by change 5301570≤f.WF; omega) (by change f.WF≤5312739; omega) ncap S Az deg onF many agree forced gap).trans gapPlan4_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan5 _ _ gapPlan5_q1 (by decide) f lift seed (by change 5312740≤f.WF; omega) (by change f.WF≤5322750; omega) ncap S Az deg onF many agree forced gap).trans gapPlan5_deg
          ·
            by_cases h_5331715 : f.WF ≤ 5331715
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan6 _ _ gapPlan6_q1 (by decide) f lift seed (by change 5322751≤f.WF; omega) (by change f.WF≤5331715; omega) ncap S Az deg onF many agree forced gap).trans gapPlan6_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan7 _ _ gapPlan7_q1 (by decide) f lift seed (by change 5331716≤f.WF; omega) (by change f.WF≤5339737; omega) ncap S Az deg onF many agree forced gap).trans gapPlan7_deg
      ·
        by_cases h_5364098 : f.WF ≤ 5364098
        ·
          by_cases h_5353303 : f.WF ≤ 5353303
          ·
            by_cases h_5346902 : f.WF ≤ 5346902
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan8 _ _ gapPlan8_q1 (by decide) f lift seed (by change 5339738≤f.WF; omega) (by change f.WF≤5346902; omega) ncap S Az deg onF many agree forced gap).trans gapPlan8_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan9 _ _ gapPlan9_q1 (by decide) f lift seed (by change 5346903≤f.WF; omega) (by change f.WF≤5353303; omega) ncap S Az deg onF many agree forced gap).trans gapPlan9_deg
          ·
            by_cases h_5359019 : f.WF ≤ 5359019
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan10 _ _ gapPlan10_q1 (by decide) f lift seed (by change 5353304≤f.WF; omega) (by change f.WF≤5359019; omega) ncap S Az deg onF many agree forced gap).trans gapPlan10_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan11 _ _ gapPlan11_q1 (by decide) f lift seed (by change 5359020≤f.WF; omega) (by change f.WF≤5364098; omega) ncap S Az deg onF many agree forced gap).trans gapPlan11_deg
        ·
          by_cases h_5372679 : f.WF ≤ 5372679
          ·
            by_cases h_5368634 : f.WF ≤ 5368634
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan12 _ _ gapPlan12_q1 (by decide) f lift seed (by change 5364099≤f.WF; omega) (by change f.WF≤5368634; omega) ncap S Az deg onF many agree forced gap).trans gapPlan12_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan13 _ _ gapPlan13_q1 (by decide) f lift seed (by change 5368635≤f.WF; omega) (by change f.WF≤5372679; omega) ncap S Az deg onF many agree forced gap).trans gapPlan13_deg
          ·
            by_cases h_5376285 : f.WF ≤ 5376285
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan14 _ _ gapPlan14_q1 (by decide) f lift seed (by change 5372680≤f.WF; omega) (by change f.WF≤5376285; omega) ncap S Az deg onF many agree forced gap).trans gapPlan14_deg
            ·
              by_cases h_5379494 : f.WF ≤ 5379494
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan15 _ _ gapPlan15_q1 (by decide) f lift seed (by change 5376286≤f.WF; omega) (by change f.WF≤5379494; omega) ncap S Az deg onF many agree forced gap).trans gapPlan15_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan16 _ _ gapPlan16_q1 (by decide) f lift seed (by change 5379495≤f.WF; omega) (by change f.WF≤5382347; omega) ncap S Az deg onF many agree forced gap).trans gapPlan16_deg
    ·
      by_cases h_5396342 : f.WF ≤ 5396342
      ·
        by_cases h_5390962 : f.WF ≤ 5390962
        ·
          by_cases h_5387164 : f.WF ≤ 5387164
          ·
            by_cases h_5384899 : f.WF ≤ 5384899
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan17 _ _ gapPlan17_q1 (by decide) f lift seed (by change 5382348≤f.WF; omega) (by change f.WF≤5384899; omega) ncap S Az deg onF many agree forced gap).trans gapPlan17_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan18 _ _ gapPlan18_q1 (by decide) f lift seed (by change 5384900≤f.WF; omega) (by change f.WF≤5387164; omega) ncap S Az deg onF many agree forced gap).trans gapPlan18_deg
          ·
            by_cases h_5389173 : f.WF ≤ 5389173
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan19 _ _ gapPlan19_q1 (by decide) f lift seed (by change 5387165≤f.WF; omega) (by change f.WF≤5389173; omega) ncap S Az deg onF many agree forced gap).trans gapPlan19_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan20 _ _ gapPlan20_q1 (by decide) f lift seed (by change 5389174≤f.WF; omega) (by change f.WF≤5390962; omega) ncap S Az deg onF many agree forced gap).trans gapPlan20_deg
        ·
          by_cases h_5393967 : f.WF ≤ 5393967
          ·
            by_cases h_5392564 : f.WF ≤ 5392564
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan21 _ _ gapPlan21_q1 (by decide) f lift seed (by change 5390963≤f.WF; omega) (by change f.WF≤5392564; omega) ncap S Az deg onF many agree forced gap).trans gapPlan21_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan22 _ _ gapPlan22_q1 (by decide) f lift seed (by change 5392565≤f.WF; omega) (by change f.WF≤5393967; omega) ncap S Az deg onF many agree forced gap).trans gapPlan22_deg
          ·
            by_cases h_5395223 : f.WF ≤ 5395223
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan23 _ _ gapPlan23_q1 (by decide) f lift seed (by change 5393968≤f.WF; omega) (by change f.WF≤5395223; omega) ncap S Az deg onF many agree forced gap).trans gapPlan23_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan24 _ _ gapPlan24_q1 (by decide) f lift seed (by change 5395224≤f.WF; omega) (by change f.WF≤5396342; omega) ncap S Az deg onF many agree forced gap).trans gapPlan24_deg
      ·
        by_cases h_5399686 : f.WF ≤ 5399686
        ·
          by_cases h_5398196 : f.WF ≤ 5398196
          ·
            by_cases h_5397323 : f.WF ≤ 5397323
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan25 _ _ gapPlan25_q1 (by decide) f lift seed (by change 5396343≤f.WF; omega) (by change f.WF≤5397323; omega) ncap S Az deg onF many agree forced gap).trans gapPlan25_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan26 _ _ gapPlan26_q1 (by decide) f lift seed (by change 5397324≤f.WF; omega) (by change f.WF≤5398196; omega) ncap S Az deg onF many agree forced gap).trans gapPlan26_deg
          ·
            by_cases h_5398981 : f.WF ≤ 5398981
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan27 _ _ gapPlan27_q1 (by decide) f lift seed (by change 5398197≤f.WF; omega) (by change f.WF≤5398981; omega) ncap S Az deg onF many agree forced gap).trans gapPlan27_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan28 _ _ gapPlan28_q1 (by decide) f lift seed (by change 5398982≤f.WF; omega) (by change f.WF≤5399686; omega) ncap S Az deg onF many agree forced gap).trans gapPlan28_deg
        ·
          by_cases h_5400835 : f.WF ≤ 5400835
          ·
            by_cases h_5400308 : f.WF ≤ 5400308
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan29 _ _ gapPlan29_q1 (by decide) f lift seed (by change 5399687≤f.WF; omega) (by change f.WF≤5400308; omega) ncap S Az deg onF many agree forced gap).trans gapPlan29_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan30 _ _ gapPlan30_q1 (by decide) f lift seed (by change 5400309≤f.WF; omega) (by change f.WF≤5400835; omega) ncap S Az deg onF many agree forced gap).trans gapPlan30_deg
          ·
            by_cases h_5401309 : f.WF ≤ 5401309
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan31 _ _ gapPlan31_q1 (by decide) f lift seed (by change 5400836≤f.WF; omega) (by change f.WF≤5401309; omega) ncap S Az deg onF many agree forced gap).trans gapPlan31_deg
            ·
              by_cases h_5401734 : f.WF ≤ 5401734
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan32 _ _ gapPlan32_q1 (by decide) f lift seed (by change 5401310≤f.WF; omega) (by change f.WF≤5401734; omega) ncap S Az deg onF many agree forced gap).trans gapPlan32_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan33 _ _ gapPlan33_q1 (by decide) f lift seed (by change 5401735≤f.WF; omega) (by change f.WF≤5402116; omega) ncap S Az deg onF many agree forced gap).trans gapPlan33_deg
  ·
    by_cases h_5404665 : f.WF ≤ 5404665
    ·
      by_cases h_5404012 : f.WF ≤ 5404012
      ·
        by_cases h_5403295 : f.WF ≤ 5403295
        ·
          by_cases h_5402769 : f.WF ≤ 5402769
          ·
            by_cases h_5402460 : f.WF ≤ 5402460
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan34 _ _ gapPlan34_q1 (by decide) f lift seed (by change 5402117≤f.WF; omega) (by change f.WF≤5402460; omega) ncap S Az deg onF many agree forced gap).trans gapPlan34_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan35 _ _ gapPlan35_q1 (by decide) f lift seed (by change 5402461≤f.WF; omega) (by change f.WF≤5402769; omega) ncap S Az deg onF many agree forced gap).trans gapPlan35_deg
          ·
            by_cases h_5403046 : f.WF ≤ 5403046
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan36 _ _ gapPlan36_q1 (by decide) f lift seed (by change 5402770≤f.WF; omega) (by change f.WF≤5403046; omega) ncap S Az deg onF many agree forced gap).trans gapPlan36_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan37 _ _ gapPlan37_q1 (by decide) f lift seed (by change 5403047≤f.WF; omega) (by change f.WF≤5403295; omega) ncap S Az deg onF many agree forced gap).trans gapPlan37_deg
        ·
          by_cases h_5403708 : f.WF ≤ 5403708
          ·
            by_cases h_5403515 : f.WF ≤ 5403515
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan38 _ _ gapPlan38_q1 (by decide) f lift seed (by change 5403296≤f.WF; omega) (by change f.WF≤5403515; omega) ncap S Az deg onF many agree forced gap).trans gapPlan38_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan39 _ _ gapPlan39_q1 (by decide) f lift seed (by change 5403516≤f.WF; omega) (by change f.WF≤5403708; omega) ncap S Az deg onF many agree forced gap).trans gapPlan39_deg
          ·
            by_cases h_5403874 : f.WF ≤ 5403874
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan40 _ _ gapPlan40_q1 (by decide) f lift seed (by change 5403709≤f.WF; omega) (by change f.WF≤5403874; omega) ncap S Az deg onF many agree forced gap).trans gapPlan40_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan41 _ _ gapPlan41_q1 (by decide) f lift seed (by change 5403875≤f.WF; omega) (by change f.WF≤5404012; omega) ncap S Az deg onF many agree forced gap).trans gapPlan41_deg
      ·
        by_cases h_5404384 : f.WF ≤ 5404384
        ·
          by_cases h_5404223 : f.WF ≤ 5404223
          ·
            by_cases h_5404127 : f.WF ≤ 5404127
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan42 _ _ gapPlan42_q1 (by decide) f lift seed (by change 5404013≤f.WF; omega) (by change f.WF≤5404127; omega) ncap S Az deg onF many agree forced gap).trans gapPlan42_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan43 _ _ gapPlan43_q1 (by decide) f lift seed (by change 5404128≤f.WF; omega) (by change f.WF≤5404223; omega) ncap S Az deg onF many agree forced gap).trans gapPlan43_deg
          ·
            by_cases h_5404308 : f.WF ≤ 5404308
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan44 _ _ gapPlan44_q1 (by decide) f lift seed (by change 5404224≤f.WF; omega) (by change f.WF≤5404308; omega) ncap S Az deg onF many agree forced gap).trans gapPlan44_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan45 _ _ gapPlan45_q1 (by decide) f lift seed (by change 5404309≤f.WF; omega) (by change f.WF≤5404384; omega) ncap S Az deg onF many agree forced gap).trans gapPlan45_deg
        ·
          by_cases h_5404515 : f.WF ≤ 5404515
          ·
            by_cases h_5404453 : f.WF ≤ 5404453
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan46 _ _ gapPlan46_q1 (by decide) f lift seed (by change 5404385≤f.WF; omega) (by change f.WF≤5404453; omega) ncap S Az deg onF many agree forced gap).trans gapPlan46_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan47 _ _ gapPlan47_q1 (by decide) f lift seed (by change 5404454≤f.WF; omega) (by change f.WF≤5404515; omega) ncap S Az deg onF many agree forced gap).trans gapPlan47_deg
          ·
            by_cases h_5404570 : f.WF ≤ 5404570
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan48 _ _ gapPlan48_q1 (by decide) f lift seed (by change 5404516≤f.WF; omega) (by change f.WF≤5404570; omega) ncap S Az deg onF many agree forced gap).trans gapPlan48_deg
            ·
              by_cases h_5404620 : f.WF ≤ 5404620
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan49 _ _ gapPlan49_q1 (by decide) f lift seed (by change 5404571≤f.WF; omega) (by change f.WF≤5404620; omega) ncap S Az deg onF many agree forced gap).trans gapPlan49_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan50 _ _ gapPlan50_q1 (by decide) f lift seed (by change 5404621≤f.WF; omega) (by change f.WF≤5404665; omega) ncap S Az deg onF many agree forced gap).trans gapPlan50_deg
    ·
      by_cases h_5404908 : f.WF ≤ 5404908
      ·
        by_cases h_5404802 : f.WF ≤ 5404802
        ·
          by_cases h_5404741 : f.WF ≤ 5404741
          ·
            by_cases h_5404705 : f.WF ≤ 5404705
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan51 _ _ gapPlan51_q1 (by decide) f lift seed (by change 5404666≤f.WF; omega) (by change f.WF≤5404705; omega) ncap S Az deg onF many agree forced gap).trans gapPlan51_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan52 _ _ gapPlan52_q1 (by decide) f lift seed (by change 5404706≤f.WF; omega) (by change f.WF≤5404741; omega) ncap S Az deg onF many agree forced gap).trans gapPlan52_deg
          ·
            by_cases h_5404773 : f.WF ≤ 5404773
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan53 _ _ gapPlan53_q1 (by decide) f lift seed (by change 5404742≤f.WF; omega) (by change f.WF≤5404773; omega) ncap S Az deg onF many agree forced gap).trans gapPlan53_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan54 _ _ gapPlan54_q1 (by decide) f lift seed (by change 5404774≤f.WF; omega) (by change f.WF≤5404802; omega) ncap S Az deg onF many agree forced gap).trans gapPlan54_deg
        ·
          by_cases h_5404851 : f.WF ≤ 5404851
          ·
            by_cases h_5404828 : f.WF ≤ 5404828
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan55 _ _ gapPlan55_q1 (by decide) f lift seed (by change 5404803≤f.WF; omega) (by change f.WF≤5404828; omega) ncap S Az deg onF many agree forced gap).trans gapPlan55_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan56 _ _ gapPlan56_q1 (by decide) f lift seed (by change 5404829≤f.WF; omega) (by change f.WF≤5404851; omega) ncap S Az deg onF many agree forced gap).trans gapPlan56_deg
          ·
            by_cases h_5404872 : f.WF ≤ 5404872
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan57 _ _ gapPlan57_q1 (by decide) f lift seed (by change 5404852≤f.WF; omega) (by change f.WF≤5404872; omega) ncap S Az deg onF many agree forced gap).trans gapPlan57_deg
            ·
              by_cases h_5404891 : f.WF ≤ 5404891
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan58 _ _ gapPlan58_q1 (by decide) f lift seed (by change 5404873≤f.WF; omega) (by change f.WF≤5404891; omega) ncap S Az deg onF many agree forced gap).trans gapPlan58_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan59 _ _ gapPlan59_q1 (by decide) f lift seed (by change 5404892≤f.WF; omega) (by change f.WF≤5404908; omega) ncap S Az deg onF many agree forced gap).trans gapPlan59_deg
      ·
        by_cases h_5404960 : f.WF ≤ 5404960
        ·
          by_cases h_5404937 : f.WF ≤ 5404937
          ·
            by_cases h_5404923 : f.WF ≤ 5404923
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan60 _ _ gapPlan60_q1 (by decide) f lift seed (by change 5404909≤f.WF; omega) (by change f.WF≤5404923; omega) ncap S Az deg onF many agree forced gap).trans gapPlan60_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan61 _ _ gapPlan61_q1 (by decide) f lift seed (by change 5404924≤f.WF; omega) (by change f.WF≤5404937; omega) ncap S Az deg onF many agree forced gap).trans gapPlan61_deg
          ·
            by_cases h_5404949 : f.WF ≤ 5404949
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan62 _ _ gapPlan62_q1 (by decide) f lift seed (by change 5404938≤f.WF; omega) (by change f.WF≤5404949; omega) ncap S Az deg onF many agree forced gap).trans gapPlan62_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan63 _ _ gapPlan63_q1 (by decide) f lift seed (by change 5404950≤f.WF; omega) (by change f.WF≤5404960; omega) ncap S Az deg onF many agree forced gap).trans gapPlan63_deg
        ·
          by_cases h_5404979 : f.WF ≤ 5404979
          ·
            by_cases h_5404970 : f.WF ≤ 5404970
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan64 _ _ gapPlan64_q1 (by decide) f lift seed (by change 5404961≤f.WF; omega) (by change f.WF≤5404970; omega) ncap S Az deg onF many agree forced gap).trans gapPlan64_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan65 _ _ gapPlan65_q1 (by decide) f lift seed (by change 5404971≤f.WF; omega) (by change f.WF≤5404979; omega) ncap S Az deg onF many agree forced gap).trans gapPlan65_deg
          ·
            by_cases h_5404987 : f.WF ≤ 5404987
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan66 _ _ gapPlan66_q1 (by decide) f lift seed (by change 5404980≤f.WF; omega) (by change f.WF≤5404987; omega) ncap S Az deg onF many agree forced gap).trans gapPlan66_deg
            ·
              by_cases h_5404994 : f.WF ≤ 5404994
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan67 _ _ gapPlan67_q1 (by decide) f lift seed (by change 5404988≤f.WF; omega) (by change f.WF≤5404994; omega) ncap S Az deg onF many agree forced gap).trans gapPlan67_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket gapPlan68 _ _ gapPlan68_q1 (by decide) f lift seed (by change 5404995≤f.WF; omega) (by change f.WF≤5405000; omega) ncap S Az deg onF many agree forced gap).trans gapPlan68_deg

theorem band2OriginalLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5872020)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤23717)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481466≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,35000≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤199999000000000000*q := by
  by_cases h_5519467 : f.WF ≤ 5519467
  ·
    by_cases h_5482916 : f.WF ≤ 5482916
    ·
      by_cases h_5415776 : f.WF ≤ 5415776
      ·
        by_cases h_5348325 : f.WF ≤ 5348325
        ·
          by_cases h_5301236 : f.WF ≤ 5301236
          ·
            by_cases h_5273575 : f.WF ≤ 5273575
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan69 199999000000000000 _ _ gapPlan69_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5273575; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan69 399998000000000000 _ _ gapPlan69_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5273575; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan70 199999000000000000 _ _ gapPlan70_q1 f seed (by change 5273576≤f.WF; omega) (by change f.WF≤5301236; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan70 399998000000000000 _ _ gapPlan70_q2 f seed (by change 5273576≤f.WF; omega) (by change f.WF≤5301236; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5326075 : f.WF ≤ 5326075
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan71 199999000000000000 _ _ gapPlan71_q1 f seed (by change 5301237≤f.WF; omega) (by change f.WF≤5326075; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan71 399998000000000000 _ _ gapPlan71_q2 f seed (by change 5301237≤f.WF; omega) (by change f.WF≤5326075; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan72 199999000000000000 _ _ gapPlan72_q1 f seed (by change 5326076≤f.WF; omega) (by change f.WF≤5348325; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan72 399998000000000000 _ _ gapPlan72_q2 f seed (by change 5326076≤f.WF; omega) (by change f.WF≤5348325; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5385973 : f.WF ≤ 5385973
          ·
            by_cases h_5368225 : f.WF ≤ 5368225
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan73 199999000000000000 _ _ gapPlan73_q1 f seed (by change 5348326≤f.WF; omega) (by change f.WF≤5368225; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan73 399998000000000000 _ _ gapPlan73_q2 f seed (by change 5348326≤f.WF; omega) (by change f.WF≤5368225; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan74 199999000000000000 _ _ gapPlan74_q1 f seed (by change 5368226≤f.WF; omega) (by change f.WF≤5385973; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan74 399998000000000000 _ _ gapPlan74_q2 f seed (by change 5368226≤f.WF; omega) (by change f.WF≤5385973; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5401750 : f.WF ≤ 5401750
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan75 199999000000000000 _ _ gapPlan75_q1 f seed (by change 5385974≤f.WF; omega) (by change f.WF≤5401750; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan75 399998000000000000 _ _ gapPlan75_q2 f seed (by change 5385974≤f.WF; omega) (by change f.WF≤5401750; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan76 199999000000000000 _ _ gapPlan76_q1 f seed (by change 5401751≤f.WF; omega) (by change f.WF≤5415776; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan76 399998000000000000 _ _ gapPlan76_q2 f seed (by change 5401751≤f.WF; omega) (by change f.WF≤5415776; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5457514 : f.WF ≤ 5457514
        ·
          by_cases h_5439191 : f.WF ≤ 5439191
          ·
            by_cases h_5428209 : f.WF ≤ 5428209
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan77 199999000000000000 _ _ gapPlan77_q1 f seed (by change 5415777≤f.WF; omega) (by change f.WF≤5428209; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan77 399998000000000000 _ _ gapPlan77_q2 f seed (by change 5415777≤f.WF; omega) (by change f.WF≤5428209; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan78 199999000000000000 _ _ gapPlan78_q1 f seed (by change 5428210≤f.WF; omega) (by change f.WF≤5439191; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan78 399998000000000000 _ _ gapPlan78_q2 f seed (by change 5428210≤f.WF; omega) (by change f.WF≤5439191; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5448920 : f.WF ≤ 5448920
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan79 199999000000000000 _ _ gapPlan79_q1 f seed (by change 5439192≤f.WF; omega) (by change f.WF≤5448920; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan79 399998000000000000 _ _ gapPlan79_q2 f seed (by change 5439192≤f.WF; omega) (by change f.WF≤5448920; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan80 199999000000000000 _ _ gapPlan80_q1 f seed (by change 5448921≤f.WF; omega) (by change f.WF≤5457514; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan80 399998000000000000 _ _ gapPlan80_q2 f seed (by change 5448921≤f.WF; omega) (by change f.WF≤5457514; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5471815 : f.WF ≤ 5471815
          ·
            by_cases h_5465104 : f.WF ≤ 5465104
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan81 199999000000000000 _ _ gapPlan81_q1 f seed (by change 5457515≤f.WF; omega) (by change f.WF≤5465104; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan81 399998000000000000 _ _ gapPlan81_q2 f seed (by change 5457515≤f.WF; omega) (by change f.WF≤5465104; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan82 199999000000000000 _ _ gapPlan82_q1 f seed (by change 5465105≤f.WF; omega) (by change f.WF≤5471815; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan82 399998000000000000 _ _ gapPlan82_q2 f seed (by change 5465105≤f.WF; omega) (by change f.WF≤5471815; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5477742 : f.WF ≤ 5477742
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan83 199999000000000000 _ _ gapPlan83_q1 f seed (by change 5471816≤f.WF; omega) (by change f.WF≤5477742; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan83 399998000000000000 _ _ gapPlan83_q2 f seed (by change 5471816≤f.WF; omega) (by change f.WF≤5477742; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan84 199999000000000000 _ _ gapPlan84_q1 f seed (by change 5477743≤f.WF; omega) (by change f.WF≤5482916; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan84 399998000000000000 _ _ gapPlan84_q2 f seed (by change 5477743≤f.WF; omega) (by change f.WF≤5482916; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5508224 : f.WF ≤ 5508224
      ·
        by_cases h_5498227 : f.WF ≤ 5498227
        ·
          by_cases h_5491486 : f.WF ≤ 5491486
          ·
            by_cases h_5487474 : f.WF ≤ 5487474
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan85 199999000000000000 _ _ gapPlan85_q1 f seed (by change 5482917≤f.WF; omega) (by change f.WF≤5487474; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan85 399998000000000000 _ _ gapPlan85_q2 f seed (by change 5482917≤f.WF; omega) (by change f.WF≤5487474; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan86 199999000000000000 _ _ gapPlan86_q1 f seed (by change 5487475≤f.WF; omega) (by change f.WF≤5491486; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan86 399998000000000000 _ _ gapPlan86_q2 f seed (by change 5487475≤f.WF; omega) (by change f.WF≤5491486; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5495062 : f.WF ≤ 5495062
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan87 199999000000000000 _ _ gapPlan87_q1 f seed (by change 5491487≤f.WF; omega) (by change f.WF≤5495062; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan87 399998000000000000 _ _ gapPlan87_q2 f seed (by change 5491487≤f.WF; omega) (by change f.WF≤5495062; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan88 199999000000000000 _ _ gapPlan88_q1 f seed (by change 5495063≤f.WF; omega) (by change f.WF≤5498227; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan88 399998000000000000 _ _ gapPlan88_q2 f seed (by change 5495063≤f.WF; omega) (by change f.WF≤5498227; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5503751 : f.WF ≤ 5503751
          ·
            by_cases h_5501105 : f.WF ≤ 5501105
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan89 199999000000000000 _ _ gapPlan89_q1 f seed (by change 5498228≤f.WF; omega) (by change f.WF≤5501105; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan89 399998000000000000 _ _ gapPlan89_q2 f seed (by change 5498228≤f.WF; omega) (by change f.WF≤5501105; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan90 199999000000000000 _ _ gapPlan90_q1 f seed (by change 5501106≤f.WF; omega) (by change f.WF≤5503751; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan90 399998000000000000 _ _ gapPlan90_q2 f seed (by change 5501106≤f.WF; omega) (by change f.WF≤5503751; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5506080 : f.WF ≤ 5506080
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan91 199999000000000000 _ _ gapPlan91_q1 f seed (by change 5503752≤f.WF; omega) (by change f.WF≤5506080; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan91 399998000000000000 _ _ gapPlan91_q2 f seed (by change 5503752≤f.WF; omega) (by change f.WF≤5506080; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan92 199999000000000000 _ _ gapPlan92_q1 f seed (by change 5506081≤f.WF; omega) (by change f.WF≤5508224; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan92 399998000000000000 _ _ gapPlan92_q2 f seed (by change 5506081≤f.WF; omega) (by change f.WF≤5508224; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5514926 : f.WF ≤ 5514926
        ·
          by_cases h_5511919 : f.WF ≤ 5511919
          ·
            by_cases h_5510197 : f.WF ≤ 5510197
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan93 199999000000000000 _ _ gapPlan93_q1 f seed (by change 5508225≤f.WF; omega) (by change f.WF≤5510197; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan93 399998000000000000 _ _ gapPlan93_q2 f seed (by change 5508225≤f.WF; omega) (by change f.WF≤5510197; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan94 199999000000000000 _ _ gapPlan94_q1 f seed (by change 5510198≤f.WF; omega) (by change f.WF≤5511919; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan94 399998000000000000 _ _ gapPlan94_q2 f seed (by change 5510198≤f.WF; omega) (by change f.WF≤5511919; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5513485 : f.WF ≤ 5513485
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan95 199999000000000000 _ _ gapPlan95_q1 f seed (by change 5511920≤f.WF; omega) (by change f.WF≤5513485; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan95 399998000000000000 _ _ gapPlan95_q2 f seed (by change 5511920≤f.WF; omega) (by change f.WF≤5513485; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan96 199999000000000000 _ _ gapPlan96_q1 f seed (by change 5513486≤f.WF; omega) (by change f.WF≤5514926; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan96 399998000000000000 _ _ gapPlan96_q2 f seed (by change 5513486≤f.WF; omega) (by change f.WF≤5514926; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5517423 : f.WF ≤ 5517423
          ·
            by_cases h_5516252 : f.WF ≤ 5516252
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan97 199999000000000000 _ _ gapPlan97_q1 f seed (by change 5514927≤f.WF; omega) (by change f.WF≤5516252; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan97 399998000000000000 _ _ gapPlan97_q2 f seed (by change 5514927≤f.WF; omega) (by change f.WF≤5516252; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan98 199999000000000000 _ _ gapPlan98_q1 f seed (by change 5516253≤f.WF; omega) (by change f.WF≤5517423; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan98 399998000000000000 _ _ gapPlan98_q2 f seed (by change 5516253≤f.WF; omega) (by change f.WF≤5517423; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5518506 : f.WF ≤ 5518506
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan99 199999000000000000 _ _ gapPlan99_q1 f seed (by change 5517424≤f.WF; omega) (by change f.WF≤5518506; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan99 399998000000000000 _ _ gapPlan99_q2 f seed (by change 5517424≤f.WF; omega) (by change f.WF≤5518506; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan100 199999000000000000 _ _ gapPlan100_q1 f seed (by change 5518507≤f.WF; omega) (by change f.WF≤5519467; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan100 399998000000000000 _ _ gapPlan100_q2 f seed (by change 5518507≤f.WF; omega) (by change f.WF≤5519467; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5527032 : f.WF ≤ 5527032
    ·
      by_cases h_5524629 : f.WF ≤ 5524629
      ·
        by_cases h_5522471 : f.WF ≤ 5522471
        ·
          by_cases h_5521094 : f.WF ≤ 5521094
          ·
            by_cases h_5520314 : f.WF ≤ 5520314
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan101 199999000000000000 _ _ gapPlan101_q1 f seed (by change 5519468≤f.WF; omega) (by change f.WF≤5520314; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan101 399998000000000000 _ _ gapPlan101_q2 f seed (by change 5519468≤f.WF; omega) (by change f.WF≤5520314; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan102 199999000000000000 _ _ gapPlan102_q1 f seed (by change 5520315≤f.WF; omega) (by change f.WF≤5521094; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan102 399998000000000000 _ _ gapPlan102_q2 f seed (by change 5520315≤f.WF; omega) (by change f.WF≤5521094; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5521811 : f.WF ≤ 5521811
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan103 199999000000000000 _ _ gapPlan103_q1 f seed (by change 5521095≤f.WF; omega) (by change f.WF≤5521811; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan103 399998000000000000 _ _ gapPlan103_q2 f seed (by change 5521095≤f.WF; omega) (by change f.WF≤5521811; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan104 199999000000000000 _ _ gapPlan104_q1 f seed (by change 5521812≤f.WF; omega) (by change f.WF≤5522471; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan104 399998000000000000 _ _ gapPlan104_q2 f seed (by change 5521812≤f.WF; omega) (by change f.WF≤5522471; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5523635 : f.WF ≤ 5523635
          ·
            by_cases h_5523079 : f.WF ≤ 5523079
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan105 199999000000000000 _ _ gapPlan105_q1 f seed (by change 5522472≤f.WF; omega) (by change f.WF≤5523079; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan105 399998000000000000 _ _ gapPlan105_q2 f seed (by change 5522472≤f.WF; omega) (by change f.WF≤5523079; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan106 199999000000000000 _ _ gapPlan106_q1 f seed (by change 5523080≤f.WF; omega) (by change f.WF≤5523635; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan106 399998000000000000 _ _ gapPlan106_q2 f seed (by change 5523080≤f.WF; omega) (by change f.WF≤5523635; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5524151 : f.WF ≤ 5524151
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan107 199999000000000000 _ _ gapPlan107_q1 f seed (by change 5523636≤f.WF; omega) (by change f.WF≤5524151; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan107 399998000000000000 _ _ gapPlan107_q2 f seed (by change 5523636≤f.WF; omega) (by change f.WF≤5524151; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan108 199999000000000000 _ _ gapPlan108_q1 f seed (by change 5524152≤f.WF; omega) (by change f.WF≤5524629; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan108 399998000000000000 _ _ gapPlan108_q2 f seed (by change 5524152≤f.WF; omega) (by change f.WF≤5524629; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5526091 : f.WF ≤ 5526091
        ·
          by_cases h_5525461 : f.WF ≤ 5525461
          ·
            by_cases h_5525072 : f.WF ≤ 5525072
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan109 199999000000000000 _ _ gapPlan109_q1 f seed (by change 5524630≤f.WF; omega) (by change f.WF≤5525072; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan109 399998000000000000 _ _ gapPlan109_q2 f seed (by change 5524630≤f.WF; omega) (by change f.WF≤5525072; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan110 199999000000000000 _ _ gapPlan110_q1 f seed (by change 5525073≤f.WF; omega) (by change f.WF≤5525461; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan110 399998000000000000 _ _ gapPlan110_q2 f seed (by change 5525073≤f.WF; omega) (by change f.WF≤5525461; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5525798 : f.WF ≤ 5525798
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan111 199999000000000000 _ _ gapPlan111_q1 f seed (by change 5525462≤f.WF; omega) (by change f.WF≤5525798; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan111 399998000000000000 _ _ gapPlan111_q2 f seed (by change 5525462≤f.WF; omega) (by change f.WF≤5525798; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan112 199999000000000000 _ _ gapPlan112_q1 f seed (by change 5525799≤f.WF; omega) (by change f.WF≤5526091; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan112 399998000000000000 _ _ gapPlan112_q2 f seed (by change 5525799≤f.WF; omega) (by change f.WF≤5526091; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5526580 : f.WF ≤ 5526580
          ·
            by_cases h_5526345 : f.WF ≤ 5526345
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan113 199999000000000000 _ _ gapPlan113_q1 f seed (by change 5526092≤f.WF; omega) (by change f.WF≤5526345; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan113 399998000000000000 _ _ gapPlan113_q2 f seed (by change 5526092≤f.WF; omega) (by change f.WF≤5526345; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan114 199999000000000000 _ _ gapPlan114_q1 f seed (by change 5526346≤f.WF; omega) (by change f.WF≤5526580; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan114 399998000000000000 _ _ gapPlan114_q2 f seed (by change 5526346≤f.WF; omega) (by change f.WF≤5526580; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5526809 : f.WF ≤ 5526809
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan115 199999000000000000 _ _ gapPlan115_q1 f seed (by change 5526581≤f.WF; omega) (by change f.WF≤5526809; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan115 399998000000000000 _ _ gapPlan115_q2 f seed (by change 5526581≤f.WF; omega) (by change f.WF≤5526809; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan116 199999000000000000 _ _ gapPlan116_q1 f seed (by change 5526810≤f.WF; omega) (by change f.WF≤5527032; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan116 399998000000000000 _ _ gapPlan116_q2 f seed (by change 5526810≤f.WF; omega) (by change f.WF≤5527032; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5530088 : f.WF ≤ 5530088
      ·
        by_cases h_5527890 : f.WF ≤ 5527890
        ·
          by_cases h_5527460 : f.WF ≤ 5527460
          ·
            by_cases h_5527249 : f.WF ≤ 5527249
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan117 199999000000000000 _ _ gapPlan117_q1 f seed (by change 5527033≤f.WF; omega) (by change f.WF≤5527249; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan117 399998000000000000 _ _ gapPlan117_q2 f seed (by change 5527033≤f.WF; omega) (by change f.WF≤5527249; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan118 199999000000000000 _ _ gapPlan118_q1 f seed (by change 5527250≤f.WF; omega) (by change f.WF≤5527460; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan118 399998000000000000 _ _ gapPlan118_q2 f seed (by change 5527250≤f.WF; omega) (by change f.WF≤5527460; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5527670 : f.WF ≤ 5527670
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan119 199999000000000000 _ _ gapPlan119_q1 f seed (by change 5527461≤f.WF; omega) (by change f.WF≤5527670; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan119 399998000000000000 _ _ gapPlan119_q2 f seed (by change 5527461≤f.WF; omega) (by change f.WF≤5527670; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan120 199999000000000000 _ _ gapPlan120_q1 f seed (by change 5527671≤f.WF; omega) (by change f.WF≤5527890; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan120 399998000000000000 _ _ gapPlan120_q2 f seed (by change 5527671≤f.WF; omega) (by change f.WF≤5527890; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5528605 : f.WF ≤ 5528605
          ·
            by_cases h_5528183 : f.WF ≤ 5528183
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan121 199999000000000000 _ _ gapPlan121_q1 f seed (by change 5527891≤f.WF; omega) (by change f.WF≤5528183; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan121 399998000000000000 _ _ gapPlan121_q2 f seed (by change 5527891≤f.WF; omega) (by change f.WF≤5528183; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan122 199999000000000000 _ _ gapPlan122_q1 f seed (by change 5528184≤f.WF; omega) (by change f.WF≤5528605; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan122 399998000000000000 _ _ gapPlan122_q2 f seed (by change 5528184≤f.WF; omega) (by change f.WF≤5528605; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5529213 : f.WF ≤ 5529213
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan123 199999000000000000 _ _ gapPlan123_q1 f seed (by change 5528606≤f.WF; omega) (by change f.WF≤5529213; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan123 399998000000000000 _ _ gapPlan123_q2 f seed (by change 5528606≤f.WF; omega) (by change f.WF≤5529213; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan124 199999000000000000 _ _ gapPlan124_q1 f seed (by change 5529214≤f.WF; omega) (by change f.WF≤5530088; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan124 399998000000000000 _ _ gapPlan124_q2 f seed (by change 5529214≤f.WF; omega) (by change f.WF≤5530088; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5539539 : f.WF ≤ 5539539
        ·
          by_cases h_5533163 : f.WF ≤ 5533163
          ·
            by_cases h_5531348 : f.WF ≤ 5531348
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan125 199999000000000000 _ _ gapPlan125_q1 f seed (by change 5530089≤f.WF; omega) (by change f.WF≤5531348; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan125 399998000000000000 _ _ gapPlan125_q2 f seed (by change 5530089≤f.WF; omega) (by change f.WF≤5531348; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan126 199999000000000000 _ _ gapPlan126_q1 f seed (by change 5531349≤f.WF; omega) (by change f.WF≤5533163; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan126 399998000000000000 _ _ gapPlan126_q2 f seed (by change 5531349≤f.WF; omega) (by change f.WF≤5533163; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5535776 : f.WF ≤ 5535776
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan127 199999000000000000 _ _ gapPlan127_q1 f seed (by change 5533164≤f.WF; omega) (by change f.WF≤5535776; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan127 399998000000000000 _ _ gapPlan127_q2 f seed (by change 5533164≤f.WF; omega) (by change f.WF≤5535776; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan128 199999000000000000 _ _ gapPlan128_q1 f seed (by change 5535777≤f.WF; omega) (by change f.WF≤5539539; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan128 399998000000000000 _ _ gapPlan128_q2 f seed (by change 5535777≤f.WF; omega) (by change f.WF≤5539539; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5552761 : f.WF ≤ 5552761
          ·
            by_cases h_5544958 : f.WF ≤ 5544958
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan129 199999000000000000 _ _ gapPlan129_q1 f seed (by change 5539540≤f.WF; omega) (by change f.WF≤5544958; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan129 399998000000000000 _ _ gapPlan129_q2 f seed (by change 5539540≤f.WF; omega) (by change f.WF≤5544958; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan130 199999000000000000 _ _ gapPlan130_q1 f seed (by change 5544959≤f.WF; omega) (by change f.WF≤5552761; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan130 399998000000000000 _ _ gapPlan130_q2 f seed (by change 5544959≤f.WF; omega) (by change f.WF≤5552761; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5563998 : f.WF ≤ 5563998
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan131 199999000000000000 _ _ gapPlan131_q1 f seed (by change 5552762≤f.WF; omega) (by change f.WF≤5563998; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan131 399998000000000000 _ _ gapPlan131_q2 f seed (by change 5552762≤f.WF; omega) (by change f.WF≤5563998; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan132 199999000000000000 _ _ gapPlan132_q1 f seed (by change 5563999≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan132 399998000000000000 _ _ gapPlan132_q2 f seed (by change 5563999≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap

theorem band2OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 23717)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481466 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 35000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases h_5519467 : f.WF ≤ 5519467
  ·
    by_cases h_5482916 : f.WF ≤ 5482916
    ·
      by_cases h_5415776 : f.WF ≤ 5415776
      ·
        by_cases h_5348325 : f.WF ≤ 5348325
        ·
          by_cases h_5301236 : f.WF ≤ 5301236
          ·
            by_cases h_5273575 : f.WF ≤ 5273575
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan69 _ _ gapPlan69_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5273575; omega) ncap S Az deg onF many agree forced gap).trans gapPlan69_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan70 _ _ gapPlan70_q1 (by decide) f lift seed (by change 5273576≤f.WF; omega) (by change f.WF≤5301236; omega) ncap S Az deg onF many agree forced gap).trans gapPlan70_deg
          ·
            by_cases h_5326075 : f.WF ≤ 5326075
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan71 _ _ gapPlan71_q1 (by decide) f lift seed (by change 5301237≤f.WF; omega) (by change f.WF≤5326075; omega) ncap S Az deg onF many agree forced gap).trans gapPlan71_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan72 _ _ gapPlan72_q1 (by decide) f lift seed (by change 5326076≤f.WF; omega) (by change f.WF≤5348325; omega) ncap S Az deg onF many agree forced gap).trans gapPlan72_deg
        ·
          by_cases h_5385973 : f.WF ≤ 5385973
          ·
            by_cases h_5368225 : f.WF ≤ 5368225
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan73 _ _ gapPlan73_q1 (by decide) f lift seed (by change 5348326≤f.WF; omega) (by change f.WF≤5368225; omega) ncap S Az deg onF many agree forced gap).trans gapPlan73_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan74 _ _ gapPlan74_q1 (by decide) f lift seed (by change 5368226≤f.WF; omega) (by change f.WF≤5385973; omega) ncap S Az deg onF many agree forced gap).trans gapPlan74_deg
          ·
            by_cases h_5401750 : f.WF ≤ 5401750
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan75 _ _ gapPlan75_q1 (by decide) f lift seed (by change 5385974≤f.WF; omega) (by change f.WF≤5401750; omega) ncap S Az deg onF many agree forced gap).trans gapPlan75_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan76 _ _ gapPlan76_q1 (by decide) f lift seed (by change 5401751≤f.WF; omega) (by change f.WF≤5415776; omega) ncap S Az deg onF many agree forced gap).trans gapPlan76_deg
      ·
        by_cases h_5457514 : f.WF ≤ 5457514
        ·
          by_cases h_5439191 : f.WF ≤ 5439191
          ·
            by_cases h_5428209 : f.WF ≤ 5428209
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan77 _ _ gapPlan77_q1 (by decide) f lift seed (by change 5415777≤f.WF; omega) (by change f.WF≤5428209; omega) ncap S Az deg onF many agree forced gap).trans gapPlan77_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan78 _ _ gapPlan78_q1 (by decide) f lift seed (by change 5428210≤f.WF; omega) (by change f.WF≤5439191; omega) ncap S Az deg onF many agree forced gap).trans gapPlan78_deg
          ·
            by_cases h_5448920 : f.WF ≤ 5448920
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan79 _ _ gapPlan79_q1 (by decide) f lift seed (by change 5439192≤f.WF; omega) (by change f.WF≤5448920; omega) ncap S Az deg onF many agree forced gap).trans gapPlan79_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan80 _ _ gapPlan80_q1 (by decide) f lift seed (by change 5448921≤f.WF; omega) (by change f.WF≤5457514; omega) ncap S Az deg onF many agree forced gap).trans gapPlan80_deg
        ·
          by_cases h_5471815 : f.WF ≤ 5471815
          ·
            by_cases h_5465104 : f.WF ≤ 5465104
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan81 _ _ gapPlan81_q1 (by decide) f lift seed (by change 5457515≤f.WF; omega) (by change f.WF≤5465104; omega) ncap S Az deg onF many agree forced gap).trans gapPlan81_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan82 _ _ gapPlan82_q1 (by decide) f lift seed (by change 5465105≤f.WF; omega) (by change f.WF≤5471815; omega) ncap S Az deg onF many agree forced gap).trans gapPlan82_deg
          ·
            by_cases h_5477742 : f.WF ≤ 5477742
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan83 _ _ gapPlan83_q1 (by decide) f lift seed (by change 5471816≤f.WF; omega) (by change f.WF≤5477742; omega) ncap S Az deg onF many agree forced gap).trans gapPlan83_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan84 _ _ gapPlan84_q1 (by decide) f lift seed (by change 5477743≤f.WF; omega) (by change f.WF≤5482916; omega) ncap S Az deg onF many agree forced gap).trans gapPlan84_deg
    ·
      by_cases h_5508224 : f.WF ≤ 5508224
      ·
        by_cases h_5498227 : f.WF ≤ 5498227
        ·
          by_cases h_5491486 : f.WF ≤ 5491486
          ·
            by_cases h_5487474 : f.WF ≤ 5487474
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan85 _ _ gapPlan85_q1 (by decide) f lift seed (by change 5482917≤f.WF; omega) (by change f.WF≤5487474; omega) ncap S Az deg onF many agree forced gap).trans gapPlan85_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan86 _ _ gapPlan86_q1 (by decide) f lift seed (by change 5487475≤f.WF; omega) (by change f.WF≤5491486; omega) ncap S Az deg onF many agree forced gap).trans gapPlan86_deg
          ·
            by_cases h_5495062 : f.WF ≤ 5495062
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan87 _ _ gapPlan87_q1 (by decide) f lift seed (by change 5491487≤f.WF; omega) (by change f.WF≤5495062; omega) ncap S Az deg onF many agree forced gap).trans gapPlan87_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan88 _ _ gapPlan88_q1 (by decide) f lift seed (by change 5495063≤f.WF; omega) (by change f.WF≤5498227; omega) ncap S Az deg onF many agree forced gap).trans gapPlan88_deg
        ·
          by_cases h_5503751 : f.WF ≤ 5503751
          ·
            by_cases h_5501105 : f.WF ≤ 5501105
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan89 _ _ gapPlan89_q1 (by decide) f lift seed (by change 5498228≤f.WF; omega) (by change f.WF≤5501105; omega) ncap S Az deg onF many agree forced gap).trans gapPlan89_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan90 _ _ gapPlan90_q1 (by decide) f lift seed (by change 5501106≤f.WF; omega) (by change f.WF≤5503751; omega) ncap S Az deg onF many agree forced gap).trans gapPlan90_deg
          ·
            by_cases h_5506080 : f.WF ≤ 5506080
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan91 _ _ gapPlan91_q1 (by decide) f lift seed (by change 5503752≤f.WF; omega) (by change f.WF≤5506080; omega) ncap S Az deg onF many agree forced gap).trans gapPlan91_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan92 _ _ gapPlan92_q1 (by decide) f lift seed (by change 5506081≤f.WF; omega) (by change f.WF≤5508224; omega) ncap S Az deg onF many agree forced gap).trans gapPlan92_deg
      ·
        by_cases h_5514926 : f.WF ≤ 5514926
        ·
          by_cases h_5511919 : f.WF ≤ 5511919
          ·
            by_cases h_5510197 : f.WF ≤ 5510197
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan93 _ _ gapPlan93_q1 (by decide) f lift seed (by change 5508225≤f.WF; omega) (by change f.WF≤5510197; omega) ncap S Az deg onF many agree forced gap).trans gapPlan93_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan94 _ _ gapPlan94_q1 (by decide) f lift seed (by change 5510198≤f.WF; omega) (by change f.WF≤5511919; omega) ncap S Az deg onF many agree forced gap).trans gapPlan94_deg
          ·
            by_cases h_5513485 : f.WF ≤ 5513485
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan95 _ _ gapPlan95_q1 (by decide) f lift seed (by change 5511920≤f.WF; omega) (by change f.WF≤5513485; omega) ncap S Az deg onF many agree forced gap).trans gapPlan95_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan96 _ _ gapPlan96_q1 (by decide) f lift seed (by change 5513486≤f.WF; omega) (by change f.WF≤5514926; omega) ncap S Az deg onF many agree forced gap).trans gapPlan96_deg
        ·
          by_cases h_5517423 : f.WF ≤ 5517423
          ·
            by_cases h_5516252 : f.WF ≤ 5516252
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan97 _ _ gapPlan97_q1 (by decide) f lift seed (by change 5514927≤f.WF; omega) (by change f.WF≤5516252; omega) ncap S Az deg onF many agree forced gap).trans gapPlan97_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan98 _ _ gapPlan98_q1 (by decide) f lift seed (by change 5516253≤f.WF; omega) (by change f.WF≤5517423; omega) ncap S Az deg onF many agree forced gap).trans gapPlan98_deg
          ·
            by_cases h_5518506 : f.WF ≤ 5518506
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan99 _ _ gapPlan99_q1 (by decide) f lift seed (by change 5517424≤f.WF; omega) (by change f.WF≤5518506; omega) ncap S Az deg onF many agree forced gap).trans gapPlan99_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan100 _ _ gapPlan100_q1 (by decide) f lift seed (by change 5518507≤f.WF; omega) (by change f.WF≤5519467; omega) ncap S Az deg onF many agree forced gap).trans gapPlan100_deg
  ·
    by_cases h_5527032 : f.WF ≤ 5527032
    ·
      by_cases h_5524629 : f.WF ≤ 5524629
      ·
        by_cases h_5522471 : f.WF ≤ 5522471
        ·
          by_cases h_5521094 : f.WF ≤ 5521094
          ·
            by_cases h_5520314 : f.WF ≤ 5520314
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan101 _ _ gapPlan101_q1 (by decide) f lift seed (by change 5519468≤f.WF; omega) (by change f.WF≤5520314; omega) ncap S Az deg onF many agree forced gap).trans gapPlan101_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan102 _ _ gapPlan102_q1 (by decide) f lift seed (by change 5520315≤f.WF; omega) (by change f.WF≤5521094; omega) ncap S Az deg onF many agree forced gap).trans gapPlan102_deg
          ·
            by_cases h_5521811 : f.WF ≤ 5521811
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan103 _ _ gapPlan103_q1 (by decide) f lift seed (by change 5521095≤f.WF; omega) (by change f.WF≤5521811; omega) ncap S Az deg onF many agree forced gap).trans gapPlan103_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan104 _ _ gapPlan104_q1 (by decide) f lift seed (by change 5521812≤f.WF; omega) (by change f.WF≤5522471; omega) ncap S Az deg onF many agree forced gap).trans gapPlan104_deg
        ·
          by_cases h_5523635 : f.WF ≤ 5523635
          ·
            by_cases h_5523079 : f.WF ≤ 5523079
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan105 _ _ gapPlan105_q1 (by decide) f lift seed (by change 5522472≤f.WF; omega) (by change f.WF≤5523079; omega) ncap S Az deg onF many agree forced gap).trans gapPlan105_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan106 _ _ gapPlan106_q1 (by decide) f lift seed (by change 5523080≤f.WF; omega) (by change f.WF≤5523635; omega) ncap S Az deg onF many agree forced gap).trans gapPlan106_deg
          ·
            by_cases h_5524151 : f.WF ≤ 5524151
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan107 _ _ gapPlan107_q1 (by decide) f lift seed (by change 5523636≤f.WF; omega) (by change f.WF≤5524151; omega) ncap S Az deg onF many agree forced gap).trans gapPlan107_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan108 _ _ gapPlan108_q1 (by decide) f lift seed (by change 5524152≤f.WF; omega) (by change f.WF≤5524629; omega) ncap S Az deg onF many agree forced gap).trans gapPlan108_deg
      ·
        by_cases h_5526091 : f.WF ≤ 5526091
        ·
          by_cases h_5525461 : f.WF ≤ 5525461
          ·
            by_cases h_5525072 : f.WF ≤ 5525072
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan109 _ _ gapPlan109_q1 (by decide) f lift seed (by change 5524630≤f.WF; omega) (by change f.WF≤5525072; omega) ncap S Az deg onF many agree forced gap).trans gapPlan109_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan110 _ _ gapPlan110_q1 (by decide) f lift seed (by change 5525073≤f.WF; omega) (by change f.WF≤5525461; omega) ncap S Az deg onF many agree forced gap).trans gapPlan110_deg
          ·
            by_cases h_5525798 : f.WF ≤ 5525798
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan111 _ _ gapPlan111_q1 (by decide) f lift seed (by change 5525462≤f.WF; omega) (by change f.WF≤5525798; omega) ncap S Az deg onF many agree forced gap).trans gapPlan111_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan112 _ _ gapPlan112_q1 (by decide) f lift seed (by change 5525799≤f.WF; omega) (by change f.WF≤5526091; omega) ncap S Az deg onF many agree forced gap).trans gapPlan112_deg
        ·
          by_cases h_5526580 : f.WF ≤ 5526580
          ·
            by_cases h_5526345 : f.WF ≤ 5526345
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan113 _ _ gapPlan113_q1 (by decide) f lift seed (by change 5526092≤f.WF; omega) (by change f.WF≤5526345; omega) ncap S Az deg onF many agree forced gap).trans gapPlan113_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan114 _ _ gapPlan114_q1 (by decide) f lift seed (by change 5526346≤f.WF; omega) (by change f.WF≤5526580; omega) ncap S Az deg onF many agree forced gap).trans gapPlan114_deg
          ·
            by_cases h_5526809 : f.WF ≤ 5526809
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan115 _ _ gapPlan115_q1 (by decide) f lift seed (by change 5526581≤f.WF; omega) (by change f.WF≤5526809; omega) ncap S Az deg onF many agree forced gap).trans gapPlan115_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan116 _ _ gapPlan116_q1 (by decide) f lift seed (by change 5526810≤f.WF; omega) (by change f.WF≤5527032; omega) ncap S Az deg onF many agree forced gap).trans gapPlan116_deg
    ·
      by_cases h_5530088 : f.WF ≤ 5530088
      ·
        by_cases h_5527890 : f.WF ≤ 5527890
        ·
          by_cases h_5527460 : f.WF ≤ 5527460
          ·
            by_cases h_5527249 : f.WF ≤ 5527249
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan117 _ _ gapPlan117_q1 (by decide) f lift seed (by change 5527033≤f.WF; omega) (by change f.WF≤5527249; omega) ncap S Az deg onF many agree forced gap).trans gapPlan117_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan118 _ _ gapPlan118_q1 (by decide) f lift seed (by change 5527250≤f.WF; omega) (by change f.WF≤5527460; omega) ncap S Az deg onF many agree forced gap).trans gapPlan118_deg
          ·
            by_cases h_5527670 : f.WF ≤ 5527670
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan119 _ _ gapPlan119_q1 (by decide) f lift seed (by change 5527461≤f.WF; omega) (by change f.WF≤5527670; omega) ncap S Az deg onF many agree forced gap).trans gapPlan119_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan120 _ _ gapPlan120_q1 (by decide) f lift seed (by change 5527671≤f.WF; omega) (by change f.WF≤5527890; omega) ncap S Az deg onF many agree forced gap).trans gapPlan120_deg
        ·
          by_cases h_5528605 : f.WF ≤ 5528605
          ·
            by_cases h_5528183 : f.WF ≤ 5528183
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan121 _ _ gapPlan121_q1 (by decide) f lift seed (by change 5527891≤f.WF; omega) (by change f.WF≤5528183; omega) ncap S Az deg onF many agree forced gap).trans gapPlan121_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan122 _ _ gapPlan122_q1 (by decide) f lift seed (by change 5528184≤f.WF; omega) (by change f.WF≤5528605; omega) ncap S Az deg onF many agree forced gap).trans gapPlan122_deg
          ·
            by_cases h_5529213 : f.WF ≤ 5529213
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan123 _ _ gapPlan123_q1 (by decide) f lift seed (by change 5528606≤f.WF; omega) (by change f.WF≤5529213; omega) ncap S Az deg onF many agree forced gap).trans gapPlan123_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan124 _ _ gapPlan124_q1 (by decide) f lift seed (by change 5529214≤f.WF; omega) (by change f.WF≤5530088; omega) ncap S Az deg onF many agree forced gap).trans gapPlan124_deg
      ·
        by_cases h_5539539 : f.WF ≤ 5539539
        ·
          by_cases h_5533163 : f.WF ≤ 5533163
          ·
            by_cases h_5531348 : f.WF ≤ 5531348
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan125 _ _ gapPlan125_q1 (by decide) f lift seed (by change 5530089≤f.WF; omega) (by change f.WF≤5531348; omega) ncap S Az deg onF many agree forced gap).trans gapPlan125_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan126 _ _ gapPlan126_q1 (by decide) f lift seed (by change 5531349≤f.WF; omega) (by change f.WF≤5533163; omega) ncap S Az deg onF many agree forced gap).trans gapPlan126_deg
          ·
            by_cases h_5535776 : f.WF ≤ 5535776
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan127 _ _ gapPlan127_q1 (by decide) f lift seed (by change 5533164≤f.WF; omega) (by change f.WF≤5535776; omega) ncap S Az deg onF many agree forced gap).trans gapPlan127_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan128 _ _ gapPlan128_q1 (by decide) f lift seed (by change 5535777≤f.WF; omega) (by change f.WF≤5539539; omega) ncap S Az deg onF many agree forced gap).trans gapPlan128_deg
        ·
          by_cases h_5552761 : f.WF ≤ 5552761
          ·
            by_cases h_5544958 : f.WF ≤ 5544958
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan129 _ _ gapPlan129_q1 (by decide) f lift seed (by change 5539540≤f.WF; omega) (by change f.WF≤5544958; omega) ncap S Az deg onF many agree forced gap).trans gapPlan129_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan130 _ _ gapPlan130_q1 (by decide) f lift seed (by change 5544959≤f.WF; omega) (by change f.WF≤5552761; omega) ncap S Az deg onF many agree forced gap).trans gapPlan130_deg
          ·
            by_cases h_5563998 : f.WF ≤ 5563998
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan131 _ _ gapPlan131_q1 (by decide) f lift seed (by change 5552762≤f.WF; omega) (by change f.WF≤5563998; omega) ncap S Az deg onF many agree forced gap).trans gapPlan131_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan132 _ _ gapPlan132_q1 (by decide) f lift seed (by change 5563999≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S Az deg onF many agree forced gap).trans gapPlan132_deg

end ProximityPrize.SubmissionBinaryLower.B6412GapBank
