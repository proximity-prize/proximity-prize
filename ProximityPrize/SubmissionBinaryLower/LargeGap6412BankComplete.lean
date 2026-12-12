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
set_option maxHeartbeats 4000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem band1OriginalLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5416600)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤22423)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481546≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤1080000000000000000*q := by
  by_cases h_5406414 : f.WF ≤ 5406414
  ·
    by_cases h_5370632 : f.WF ≤ 5370632
    ·
      by_cases h_5315348 : f.WF ≤ 5315348
      ·
        by_cases h_5268033 : f.WF ≤ 5268033
        ·
          by_cases h_5248159 : f.WF ≤ 5248159
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan0 1080000000000000000 _ _ gapPlan0_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5248159; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan0 2160000000000000000 _ _ gapPlan0_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5248159; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan1 1080000000000000000 _ _ gapPlan1_q1 f seed (by change 5248160≤f.WF; omega) (by change f.WF≤5268033; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan1 2160000000000000000 _ _ gapPlan1_q2 f seed (by change 5248160≤f.WF; omega) (by change f.WF≤5268033; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5285723 : f.WF ≤ 5285723
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan2 1080000000000000000 _ _ gapPlan2_q1 f seed (by change 5268034≤f.WF; omega) (by change f.WF≤5285723; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan2 2160000000000000000 _ _ gapPlan2_q2 f seed (by change 5268034≤f.WF; omega) (by change f.WF≤5285723; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5301429 : f.WF ≤ 5301429
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan3 1080000000000000000 _ _ gapPlan3_q1 f seed (by change 5285724≤f.WF; omega) (by change f.WF≤5301429; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan3 2160000000000000000 _ _ gapPlan3_q2 f seed (by change 5285724≤f.WF; omega) (by change f.WF≤5301429; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan4 1080000000000000000 _ _ gapPlan4_q1 f seed (by change 5301430≤f.WF; omega) (by change f.WF≤5315348; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan4 2160000000000000000 _ _ gapPlan4_q2 f seed (by change 5301430≤f.WF; omega) (by change f.WF≤5315348; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5348161 : f.WF ≤ 5348161
        ·
          by_cases h_5327669 : f.WF ≤ 5327669
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan5 1080000000000000000 _ _ gapPlan5_q1 f seed (by change 5315349≤f.WF; omega) (by change f.WF≤5327669; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan5 2160000000000000000 _ _ gapPlan5_q2 f seed (by change 5315349≤f.WF; omega) (by change f.WF≤5327669; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5338551 : f.WF ≤ 5338551
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan6 1080000000000000000 _ _ gapPlan6_q1 f seed (by change 5327670≤f.WF; omega) (by change f.WF≤5338551; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan6 2160000000000000000 _ _ gapPlan6_q2 f seed (by change 5327670≤f.WF; omega) (by change f.WF≤5338551; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan7 1080000000000000000 _ _ gapPlan7_q1 f seed (by change 5338552≤f.WF; omega) (by change f.WF≤5348161; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan7 2160000000000000000 _ _ gapPlan7_q2 f seed (by change 5338552≤f.WF; omega) (by change f.WF≤5348161; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5356630 : f.WF ≤ 5356630
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan8 1080000000000000000 _ _ gapPlan8_q1 f seed (by change 5348162≤f.WF; omega) (by change f.WF≤5356630; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan8 2160000000000000000 _ _ gapPlan8_q2 f seed (by change 5348162≤f.WF; omega) (by change f.WF≤5356630; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5364075 : f.WF ≤ 5364075
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan9 1080000000000000000 _ _ gapPlan9_q1 f seed (by change 5356631≤f.WF; omega) (by change f.WF≤5364075; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan9 2160000000000000000 _ _ gapPlan9_q2 f seed (by change 5356631≤f.WF; omega) (by change f.WF≤5364075; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan10 1080000000000000000 _ _ gapPlan10_q1 f seed (by change 5364076≤f.WF; omega) (by change f.WF≤5370632; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan10 2160000000000000000 _ _ gapPlan10_q2 f seed (by change 5364076≤f.WF; omega) (by change f.WF≤5370632; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5393203 : f.WF ≤ 5393203
      ·
        by_cases h_5381449 : f.WF ≤ 5381449
        ·
          by_cases h_5376395 : f.WF ≤ 5376395
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan11 1080000000000000000 _ _ gapPlan11_q1 f seed (by change 5370633≤f.WF; omega) (by change f.WF≤5376395; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan11 2160000000000000000 _ _ gapPlan11_q2 f seed (by change 5370633≤f.WF; omega) (by change f.WF≤5376395; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan12 1080000000000000000 _ _ gapPlan12_q1 f seed (by change 5376396≤f.WF; omega) (by change f.WF≤5381449; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan12 2160000000000000000 _ _ gapPlan12_q2 f seed (by change 5376396≤f.WF; omega) (by change f.WF≤5381449; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5385903 : f.WF ≤ 5385903
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan13 1080000000000000000 _ _ gapPlan13_q1 f seed (by change 5381450≤f.WF; omega) (by change f.WF≤5385903; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan13 2160000000000000000 _ _ gapPlan13_q2 f seed (by change 5381450≤f.WF; omega) (by change f.WF≤5385903; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5389789 : f.WF ≤ 5389789
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan14 1080000000000000000 _ _ gapPlan14_q1 f seed (by change 5385904≤f.WF; omega) (by change f.WF≤5389789; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan14 2160000000000000000 _ _ gapPlan14_q2 f seed (by change 5385904≤f.WF; omega) (by change f.WF≤5389789; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan15 1080000000000000000 _ _ gapPlan15_q1 f seed (by change 5389790≤f.WF; omega) (by change f.WF≤5393203; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan15 2160000000000000000 _ _ gapPlan15_q2 f seed (by change 5389790≤f.WF; omega) (by change f.WF≤5393203; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5401104 : f.WF ≤ 5401104
        ·
          by_cases h_5396197 : f.WF ≤ 5396197
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan16 1080000000000000000 _ _ gapPlan16_q1 f seed (by change 5393204≤f.WF; omega) (by change f.WF≤5396197; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan16 2160000000000000000 _ _ gapPlan16_q2 f seed (by change 5393204≤f.WF; omega) (by change f.WF≤5396197; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5398817 : f.WF ≤ 5398817
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan17 1080000000000000000 _ _ gapPlan17_q1 f seed (by change 5396198≤f.WF; omega) (by change f.WF≤5398817; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan17 2160000000000000000 _ _ gapPlan17_q2 f seed (by change 5396198≤f.WF; omega) (by change f.WF≤5398817; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan18 1080000000000000000 _ _ gapPlan18_q1 f seed (by change 5398818≤f.WF; omega) (by change f.WF≤5401104; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan18 2160000000000000000 _ _ gapPlan18_q2 f seed (by change 5398818≤f.WF; omega) (by change f.WF≤5401104; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5403128 : f.WF ≤ 5403128
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan19 1080000000000000000 _ _ gapPlan19_q1 f seed (by change 5401105≤f.WF; omega) (by change f.WF≤5403128; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan19 2160000000000000000 _ _ gapPlan19_q2 f seed (by change 5401105≤f.WF; omega) (by change f.WF≤5403128; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5404890 : f.WF ≤ 5404890
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan20 1080000000000000000 _ _ gapPlan20_q1 f seed (by change 5403129≤f.WF; omega) (by change f.WF≤5404890; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan20 2160000000000000000 _ _ gapPlan20_q2 f seed (by change 5403129≤f.WF; omega) (by change f.WF≤5404890; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan21 1080000000000000000 _ _ gapPlan21_q1 f seed (by change 5404891≤f.WF; omega) (by change f.WF≤5406414; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan21 2160000000000000000 _ _ gapPlan21_q2 f seed (by change 5404891≤f.WF; omega) (by change f.WF≤5406414; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5414723 : f.WF ≤ 5414723
    ·
      by_cases h_5411682 : f.WF ≤ 5411682
      ·
        by_cases h_5408948 : f.WF ≤ 5408948
        ·
          by_cases h_5407766 : f.WF ≤ 5407766
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan22 1080000000000000000 _ _ gapPlan22_q1 f seed (by change 5406415≤f.WF; omega) (by change f.WF≤5407766; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan22 2160000000000000000 _ _ gapPlan22_q2 f seed (by change 5406415≤f.WF; omega) (by change f.WF≤5407766; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan23 1080000000000000000 _ _ gapPlan23_q1 f seed (by change 5407767≤f.WF; omega) (by change f.WF≤5408948; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan23 2160000000000000000 _ _ gapPlan23_q2 f seed (by change 5407767≤f.WF; omega) (by change f.WF≤5408948; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5409974 : f.WF ≤ 5409974
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan24 1080000000000000000 _ _ gapPlan24_q1 f seed (by change 5408949≤f.WF; omega) (by change f.WF≤5409974; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan24 2160000000000000000 _ _ gapPlan24_q2 f seed (by change 5408949≤f.WF; omega) (by change f.WF≤5409974; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5410883 : f.WF ≤ 5410883
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan25 1080000000000000000 _ _ gapPlan25_q1 f seed (by change 5409975≤f.WF; omega) (by change f.WF≤5410883; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan25 2160000000000000000 _ _ gapPlan25_q2 f seed (by change 5409975≤f.WF; omega) (by change f.WF≤5410883; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan26 1080000000000000000 _ _ gapPlan26_q1 f seed (by change 5410884≤f.WF; omega) (by change f.WF≤5411682; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan26 2160000000000000000 _ _ gapPlan26_q2 f seed (by change 5410884≤f.WF; omega) (by change f.WF≤5411682; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5413488 : f.WF ≤ 5413488
        ·
          by_cases h_5412358 : f.WF ≤ 5412358
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan27 1080000000000000000 _ _ gapPlan27_q1 f seed (by change 5411683≤f.WF; omega) (by change f.WF≤5412358; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan27 2160000000000000000 _ _ gapPlan27_q2 f seed (by change 5411683≤f.WF; omega) (by change f.WF≤5412358; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5412957 : f.WF ≤ 5412957
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan28 1080000000000000000 _ _ gapPlan28_q1 f seed (by change 5412359≤f.WF; omega) (by change f.WF≤5412957; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan28 2160000000000000000 _ _ gapPlan28_q2 f seed (by change 5412359≤f.WF; omega) (by change f.WF≤5412957; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan29 1080000000000000000 _ _ gapPlan29_q1 f seed (by change 5412958≤f.WF; omega) (by change f.WF≤5413488; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan29 2160000000000000000 _ _ gapPlan29_q2 f seed (by change 5412958≤f.WF; omega) (by change f.WF≤5413488; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5413959 : f.WF ≤ 5413959
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan30 1080000000000000000 _ _ gapPlan30_q1 f seed (by change 5413489≤f.WF; omega) (by change f.WF≤5413959; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan30 2160000000000000000 _ _ gapPlan30_q2 f seed (by change 5413489≤f.WF; omega) (by change f.WF≤5413959; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5414377 : f.WF ≤ 5414377
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan31 1080000000000000000 _ _ gapPlan31_q1 f seed (by change 5413960≤f.WF; omega) (by change f.WF≤5414377; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan31 2160000000000000000 _ _ gapPlan31_q2 f seed (by change 5413960≤f.WF; omega) (by change f.WF≤5414377; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan32 1080000000000000000 _ _ gapPlan32_q1 f seed (by change 5414378≤f.WF; omega) (by change f.WF≤5414723; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan32 2160000000000000000 _ _ gapPlan32_q2 f seed (by change 5414378≤f.WF; omega) (by change f.WF≤5414723; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5415879 : f.WF ≤ 5415879
      ·
        by_cases h_5415270 : f.WF ≤ 5415270
        ·
          by_cases h_5415013 : f.WF ≤ 5415013
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan33 1080000000000000000 _ _ gapPlan33_q1 f seed (by change 5414724≤f.WF; omega) (by change f.WF≤5415013; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan33 2160000000000000000 _ _ gapPlan33_q2 f seed (by change 5414724≤f.WF; omega) (by change f.WF≤5415013; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan34 1080000000000000000 _ _ gapPlan34_q1 f seed (by change 5415014≤f.WF; omega) (by change f.WF≤5415270; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan34 2160000000000000000 _ _ gapPlan34_q2 f seed (by change 5415014≤f.WF; omega) (by change f.WF≤5415270; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5415498 : f.WF ≤ 5415498
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan35 1080000000000000000 _ _ gapPlan35_q1 f seed (by change 5415271≤f.WF; omega) (by change f.WF≤5415498; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan35 2160000000000000000 _ _ gapPlan35_q2 f seed (by change 5415271≤f.WF; omega) (by change f.WF≤5415498; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5415700 : f.WF ≤ 5415700
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan36 1080000000000000000 _ _ gapPlan36_q1 f seed (by change 5415499≤f.WF; omega) (by change f.WF≤5415700; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan36 2160000000000000000 _ _ gapPlan36_q2 f seed (by change 5415499≤f.WF; omega) (by change f.WF≤5415700; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan37 1080000000000000000 _ _ gapPlan37_q1 f seed (by change 5415701≤f.WF; omega) (by change f.WF≤5415879; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan37 2160000000000000000 _ _ gapPlan37_q2 f seed (by change 5415701≤f.WF; omega) (by change f.WF≤5415879; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5416304 : f.WF ≤ 5416304
        ·
          by_cases h_5416038 : f.WF ≤ 5416038
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan38 1080000000000000000 _ _ gapPlan38_q1 f seed (by change 5415880≤f.WF; omega) (by change f.WF≤5416038; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan38 2160000000000000000 _ _ gapPlan38_q2 f seed (by change 5415880≤f.WF; omega) (by change f.WF≤5416038; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5416179 : f.WF ≤ 5416179
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan39 1080000000000000000 _ _ gapPlan39_q1 f seed (by change 5416039≤f.WF; omega) (by change f.WF≤5416179; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan39 2160000000000000000 _ _ gapPlan39_q2 f seed (by change 5416039≤f.WF; omega) (by change f.WF≤5416179; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan40 1080000000000000000 _ _ gapPlan40_q1 f seed (by change 5416180≤f.WF; omega) (by change f.WF≤5416304; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan40 2160000000000000000 _ _ gapPlan40_q2 f seed (by change 5416180≤f.WF; omega) (by change f.WF≤5416304; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5416415 : f.WF ≤ 5416415
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan41 1080000000000000000 _ _ gapPlan41_q1 f seed (by change 5416305≤f.WF; omega) (by change f.WF≤5416415; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan41 2160000000000000000 _ _ gapPlan41_q2 f seed (by change 5416305≤f.WF; omega) (by change f.WF≤5416415; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5416513 : f.WF ≤ 5416513
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan42 1080000000000000000 _ _ gapPlan42_q1 f seed (by change 5416416≤f.WF; omega) (by change f.WF≤5416513; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan42 2160000000000000000 _ _ gapPlan42_q2 f seed (by change 5416416≤f.WF; omega) (by change f.WF≤5416513; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan43 1080000000000000000 _ _ gapPlan43_q1 f seed (by change 5416514≤f.WF; omega) (by change f.WF≤5416600; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan43 2160000000000000000 _ _ gapPlan43_q2 f seed (by change 5416514≤f.WF; omega) (by change f.WF≤5416600; omega) ncap S P Az deg onF many agree bad forced gap

theorem band1OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5416600)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 22423)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481546 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 8000 := by
  by_cases h_5406414 : f.WF ≤ 5406414
  ·
    by_cases h_5370632 : f.WF ≤ 5370632
    ·
      by_cases h_5315348 : f.WF ≤ 5315348
      ·
        by_cases h_5268033 : f.WF ≤ 5268033
        ·
          by_cases h_5248159 : f.WF ≤ 5248159
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan0 _ _ gapPlan0_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5248159; omega) ncap S Az deg onF many agree forced gap).trans gapPlan0_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan1 _ _ gapPlan1_q1 (by decide) f lift seed (by change 5248160≤f.WF; omega) (by change f.WF≤5268033; omega) ncap S Az deg onF many agree forced gap).trans gapPlan1_deg
        ·
          by_cases h_5285723 : f.WF ≤ 5285723
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan2 _ _ gapPlan2_q1 (by decide) f lift seed (by change 5268034≤f.WF; omega) (by change f.WF≤5285723; omega) ncap S Az deg onF many agree forced gap).trans gapPlan2_deg
          ·
            by_cases h_5301429 : f.WF ≤ 5301429
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan3 _ _ gapPlan3_q1 (by decide) f lift seed (by change 5285724≤f.WF; omega) (by change f.WF≤5301429; omega) ncap S Az deg onF many agree forced gap).trans gapPlan3_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan4 _ _ gapPlan4_q1 (by decide) f lift seed (by change 5301430≤f.WF; omega) (by change f.WF≤5315348; omega) ncap S Az deg onF many agree forced gap).trans gapPlan4_deg
      ·
        by_cases h_5348161 : f.WF ≤ 5348161
        ·
          by_cases h_5327669 : f.WF ≤ 5327669
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan5 _ _ gapPlan5_q1 (by decide) f lift seed (by change 5315349≤f.WF; omega) (by change f.WF≤5327669; omega) ncap S Az deg onF many agree forced gap).trans gapPlan5_deg
          ·
            by_cases h_5338551 : f.WF ≤ 5338551
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan6 _ _ gapPlan6_q1 (by decide) f lift seed (by change 5327670≤f.WF; omega) (by change f.WF≤5338551; omega) ncap S Az deg onF many agree forced gap).trans gapPlan6_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan7 _ _ gapPlan7_q1 (by decide) f lift seed (by change 5338552≤f.WF; omega) (by change f.WF≤5348161; omega) ncap S Az deg onF many agree forced gap).trans gapPlan7_deg
        ·
          by_cases h_5356630 : f.WF ≤ 5356630
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan8 _ _ gapPlan8_q1 (by decide) f lift seed (by change 5348162≤f.WF; omega) (by change f.WF≤5356630; omega) ncap S Az deg onF many agree forced gap).trans gapPlan8_deg
          ·
            by_cases h_5364075 : f.WF ≤ 5364075
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan9 _ _ gapPlan9_q1 (by decide) f lift seed (by change 5356631≤f.WF; omega) (by change f.WF≤5364075; omega) ncap S Az deg onF many agree forced gap).trans gapPlan9_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan10 _ _ gapPlan10_q1 (by decide) f lift seed (by change 5364076≤f.WF; omega) (by change f.WF≤5370632; omega) ncap S Az deg onF many agree forced gap).trans gapPlan10_deg
    ·
      by_cases h_5393203 : f.WF ≤ 5393203
      ·
        by_cases h_5381449 : f.WF ≤ 5381449
        ·
          by_cases h_5376395 : f.WF ≤ 5376395
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan11 _ _ gapPlan11_q1 (by decide) f lift seed (by change 5370633≤f.WF; omega) (by change f.WF≤5376395; omega) ncap S Az deg onF many agree forced gap).trans gapPlan11_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan12 _ _ gapPlan12_q1 (by decide) f lift seed (by change 5376396≤f.WF; omega) (by change f.WF≤5381449; omega) ncap S Az deg onF many agree forced gap).trans gapPlan12_deg
        ·
          by_cases h_5385903 : f.WF ≤ 5385903
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan13 _ _ gapPlan13_q1 (by decide) f lift seed (by change 5381450≤f.WF; omega) (by change f.WF≤5385903; omega) ncap S Az deg onF many agree forced gap).trans gapPlan13_deg
          ·
            by_cases h_5389789 : f.WF ≤ 5389789
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan14 _ _ gapPlan14_q1 (by decide) f lift seed (by change 5385904≤f.WF; omega) (by change f.WF≤5389789; omega) ncap S Az deg onF many agree forced gap).trans gapPlan14_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan15 _ _ gapPlan15_q1 (by decide) f lift seed (by change 5389790≤f.WF; omega) (by change f.WF≤5393203; omega) ncap S Az deg onF many agree forced gap).trans gapPlan15_deg
      ·
        by_cases h_5401104 : f.WF ≤ 5401104
        ·
          by_cases h_5396197 : f.WF ≤ 5396197
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan16 _ _ gapPlan16_q1 (by decide) f lift seed (by change 5393204≤f.WF; omega) (by change f.WF≤5396197; omega) ncap S Az deg onF many agree forced gap).trans gapPlan16_deg
          ·
            by_cases h_5398817 : f.WF ≤ 5398817
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan17 _ _ gapPlan17_q1 (by decide) f lift seed (by change 5396198≤f.WF; omega) (by change f.WF≤5398817; omega) ncap S Az deg onF many agree forced gap).trans gapPlan17_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan18 _ _ gapPlan18_q1 (by decide) f lift seed (by change 5398818≤f.WF; omega) (by change f.WF≤5401104; omega) ncap S Az deg onF many agree forced gap).trans gapPlan18_deg
        ·
          by_cases h_5403128 : f.WF ≤ 5403128
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan19 _ _ gapPlan19_q1 (by decide) f lift seed (by change 5401105≤f.WF; omega) (by change f.WF≤5403128; omega) ncap S Az deg onF many agree forced gap).trans gapPlan19_deg
          ·
            by_cases h_5404890 : f.WF ≤ 5404890
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan20 _ _ gapPlan20_q1 (by decide) f lift seed (by change 5403129≤f.WF; omega) (by change f.WF≤5404890; omega) ncap S Az deg onF many agree forced gap).trans gapPlan20_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan21 _ _ gapPlan21_q1 (by decide) f lift seed (by change 5404891≤f.WF; omega) (by change f.WF≤5406414; omega) ncap S Az deg onF many agree forced gap).trans gapPlan21_deg
  ·
    by_cases h_5414723 : f.WF ≤ 5414723
    ·
      by_cases h_5411682 : f.WF ≤ 5411682
      ·
        by_cases h_5408948 : f.WF ≤ 5408948
        ·
          by_cases h_5407766 : f.WF ≤ 5407766
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan22 _ _ gapPlan22_q1 (by decide) f lift seed (by change 5406415≤f.WF; omega) (by change f.WF≤5407766; omega) ncap S Az deg onF many agree forced gap).trans gapPlan22_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan23 _ _ gapPlan23_q1 (by decide) f lift seed (by change 5407767≤f.WF; omega) (by change f.WF≤5408948; omega) ncap S Az deg onF many agree forced gap).trans gapPlan23_deg
        ·
          by_cases h_5409974 : f.WF ≤ 5409974
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan24 _ _ gapPlan24_q1 (by decide) f lift seed (by change 5408949≤f.WF; omega) (by change f.WF≤5409974; omega) ncap S Az deg onF many agree forced gap).trans gapPlan24_deg
          ·
            by_cases h_5410883 : f.WF ≤ 5410883
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan25 _ _ gapPlan25_q1 (by decide) f lift seed (by change 5409975≤f.WF; omega) (by change f.WF≤5410883; omega) ncap S Az deg onF many agree forced gap).trans gapPlan25_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan26 _ _ gapPlan26_q1 (by decide) f lift seed (by change 5410884≤f.WF; omega) (by change f.WF≤5411682; omega) ncap S Az deg onF many agree forced gap).trans gapPlan26_deg
      ·
        by_cases h_5413488 : f.WF ≤ 5413488
        ·
          by_cases h_5412358 : f.WF ≤ 5412358
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan27 _ _ gapPlan27_q1 (by decide) f lift seed (by change 5411683≤f.WF; omega) (by change f.WF≤5412358; omega) ncap S Az deg onF many agree forced gap).trans gapPlan27_deg
          ·
            by_cases h_5412957 : f.WF ≤ 5412957
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan28 _ _ gapPlan28_q1 (by decide) f lift seed (by change 5412359≤f.WF; omega) (by change f.WF≤5412957; omega) ncap S Az deg onF many agree forced gap).trans gapPlan28_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan29 _ _ gapPlan29_q1 (by decide) f lift seed (by change 5412958≤f.WF; omega) (by change f.WF≤5413488; omega) ncap S Az deg onF many agree forced gap).trans gapPlan29_deg
        ·
          by_cases h_5413959 : f.WF ≤ 5413959
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan30 _ _ gapPlan30_q1 (by decide) f lift seed (by change 5413489≤f.WF; omega) (by change f.WF≤5413959; omega) ncap S Az deg onF many agree forced gap).trans gapPlan30_deg
          ·
            by_cases h_5414377 : f.WF ≤ 5414377
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan31 _ _ gapPlan31_q1 (by decide) f lift seed (by change 5413960≤f.WF; omega) (by change f.WF≤5414377; omega) ncap S Az deg onF many agree forced gap).trans gapPlan31_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan32 _ _ gapPlan32_q1 (by decide) f lift seed (by change 5414378≤f.WF; omega) (by change f.WF≤5414723; omega) ncap S Az deg onF many agree forced gap).trans gapPlan32_deg
    ·
      by_cases h_5415879 : f.WF ≤ 5415879
      ·
        by_cases h_5415270 : f.WF ≤ 5415270
        ·
          by_cases h_5415013 : f.WF ≤ 5415013
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan33 _ _ gapPlan33_q1 (by decide) f lift seed (by change 5414724≤f.WF; omega) (by change f.WF≤5415013; omega) ncap S Az deg onF many agree forced gap).trans gapPlan33_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan34 _ _ gapPlan34_q1 (by decide) f lift seed (by change 5415014≤f.WF; omega) (by change f.WF≤5415270; omega) ncap S Az deg onF many agree forced gap).trans gapPlan34_deg
        ·
          by_cases h_5415498 : f.WF ≤ 5415498
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan35 _ _ gapPlan35_q1 (by decide) f lift seed (by change 5415271≤f.WF; omega) (by change f.WF≤5415498; omega) ncap S Az deg onF many agree forced gap).trans gapPlan35_deg
          ·
            by_cases h_5415700 : f.WF ≤ 5415700
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan36 _ _ gapPlan36_q1 (by decide) f lift seed (by change 5415499≤f.WF; omega) (by change f.WF≤5415700; omega) ncap S Az deg onF many agree forced gap).trans gapPlan36_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan37 _ _ gapPlan37_q1 (by decide) f lift seed (by change 5415701≤f.WF; omega) (by change f.WF≤5415879; omega) ncap S Az deg onF many agree forced gap).trans gapPlan37_deg
      ·
        by_cases h_5416304 : f.WF ≤ 5416304
        ·
          by_cases h_5416038 : f.WF ≤ 5416038
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan38 _ _ gapPlan38_q1 (by decide) f lift seed (by change 5415880≤f.WF; omega) (by change f.WF≤5416038; omega) ncap S Az deg onF many agree forced gap).trans gapPlan38_deg
          ·
            by_cases h_5416179 : f.WF ≤ 5416179
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan39 _ _ gapPlan39_q1 (by decide) f lift seed (by change 5416039≤f.WF; omega) (by change f.WF≤5416179; omega) ncap S Az deg onF many agree forced gap).trans gapPlan39_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan40 _ _ gapPlan40_q1 (by decide) f lift seed (by change 5416180≤f.WF; omega) (by change f.WF≤5416304; omega) ncap S Az deg onF many agree forced gap).trans gapPlan40_deg
        ·
          by_cases h_5416415 : f.WF ≤ 5416415
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan41 _ _ gapPlan41_q1 (by decide) f lift seed (by change 5416305≤f.WF; omega) (by change f.WF≤5416415; omega) ncap S Az deg onF many agree forced gap).trans gapPlan41_deg
          ·
            by_cases h_5416513 : f.WF ≤ 5416513
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan42 _ _ gapPlan42_q1 (by decide) f lift seed (by change 5416416≤f.WF; omega) (by change f.WF≤5416513; omega) ncap S Az deg onF many agree forced gap).trans gapPlan42_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan43 _ _ gapPlan43_q1 (by decide) f lift seed (by change 5416514≤f.WF; omega) (by change f.WF≤5416600; omega) ncap S Az deg onF many agree forced gap).trans gapPlan43_deg

theorem band2OriginalLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5872020)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤22423)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481546≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,33500≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤360000000000000000*q := by
  by_cases h_5514134 : f.WF ≤ 5514134
  ·
    by_cases h_5462423 : f.WF ≤ 5462423
    ·
      by_cases h_5381845 : f.WF ≤ 5381845
      ·
        by_cases h_5309718 : f.WF ≤ 5309718
        ·
          by_cases h_5258743 : f.WF ≤ 5258743
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan44 360000000000000000 _ _ gapPlan44_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5258743; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan44 720000000000000000 _ _ gapPlan44_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5258743; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5285753 : f.WF ≤ 5285753
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan45 360000000000000000 _ _ gapPlan45_q1 f seed (by change 5258744≤f.WF; omega) (by change f.WF≤5285753; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan45 720000000000000000 _ _ gapPlan45_q2 f seed (by change 5258744≤f.WF; omega) (by change f.WF≤5285753; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan46 360000000000000000 _ _ gapPlan46_q1 f seed (by change 5285754≤f.WF; omega) (by change f.WF≤5309718; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan46 720000000000000000 _ _ gapPlan46_q2 f seed (by change 5285754≤f.WF; omega) (by change f.WF≤5309718; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5349613 : f.WF ≤ 5349613
          ·
            by_cases h_5330908 : f.WF ≤ 5330908
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan47 360000000000000000 _ _ gapPlan47_q1 f seed (by change 5309719≤f.WF; omega) (by change f.WF≤5330908; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan47 720000000000000000 _ _ gapPlan47_q2 f seed (by change 5309719≤f.WF; omega) (by change f.WF≤5330908; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan48 360000000000000000 _ _ gapPlan48_q1 f seed (by change 5330909≤f.WF; omega) (by change f.WF≤5349613; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan48 720000000000000000 _ _ gapPlan48_q2 f seed (by change 5330909≤f.WF; omega) (by change f.WF≤5349613; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5366493 : f.WF ≤ 5366493
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan49 360000000000000000 _ _ gapPlan49_q1 f seed (by change 5349614≤f.WF; omega) (by change f.WF≤5366493; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan49 720000000000000000 _ _ gapPlan49_q2 f seed (by change 5349614≤f.WF; omega) (by change f.WF≤5366493; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan50 360000000000000000 _ _ gapPlan50_q1 f seed (by change 5366494≤f.WF; omega) (by change f.WF≤5381845; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan50 720000000000000000 _ _ gapPlan50_q2 f seed (by change 5366494≤f.WF; omega) (by change f.WF≤5381845; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5430190 : f.WF ≤ 5430190
        ·
          by_cases h_5408436 : f.WF ≤ 5408436
          ·
            by_cases h_5395787 : f.WF ≤ 5395787
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan51 360000000000000000 _ _ gapPlan51_q1 f seed (by change 5381846≤f.WF; omega) (by change f.WF≤5395787; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan51 720000000000000000 _ _ gapPlan51_q2 f seed (by change 5381846≤f.WF; omega) (by change f.WF≤5395787; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan52 360000000000000000 _ _ gapPlan52_q1 f seed (by change 5395788≤f.WF; omega) (by change f.WF≤5408436; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan52 720000000000000000 _ _ gapPlan52_q2 f seed (by change 5395788≤f.WF; omega) (by change f.WF≤5408436; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5419847 : f.WF ≤ 5419847
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan53 360000000000000000 _ _ gapPlan53_q1 f seed (by change 5408437≤f.WF; omega) (by change f.WF≤5419847; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan53 720000000000000000 _ _ gapPlan53_q2 f seed (by change 5408437≤f.WF; omega) (by change f.WF≤5419847; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan54 360000000000000000 _ _ gapPlan54_q1 f seed (by change 5419848≤f.WF; omega) (by change f.WF≤5430190; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan54 720000000000000000 _ _ gapPlan54_q2 f seed (by change 5419848≤f.WF; omega) (by change f.WF≤5430190; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5447949 : f.WF ≤ 5447949
          ·
            by_cases h_5439542 : f.WF ≤ 5439542
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan55 360000000000000000 _ _ gapPlan55_q1 f seed (by change 5430191≤f.WF; omega) (by change f.WF≤5439542; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan55 720000000000000000 _ _ gapPlan55_q2 f seed (by change 5430191≤f.WF; omega) (by change f.WF≤5439542; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan56 360000000000000000 _ _ gapPlan56_q1 f seed (by change 5439543≤f.WF; omega) (by change f.WF≤5447949; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan56 720000000000000000 _ _ gapPlan56_q2 f seed (by change 5439543≤f.WF; omega) (by change f.WF≤5447949; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5455560 : f.WF ≤ 5455560
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan57 360000000000000000 _ _ gapPlan57_q1 f seed (by change 5447950≤f.WF; omega) (by change f.WF≤5455560; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan57 720000000000000000 _ _ gapPlan57_q2 f seed (by change 5447950≤f.WF; omega) (by change f.WF≤5455560; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan58 360000000000000000 _ _ gapPlan58_q1 f seed (by change 5455561≤f.WF; omega) (by change f.WF≤5462423; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan58 720000000000000000 _ _ gapPlan58_q2 f seed (by change 5455561≤f.WF; omega) (by change f.WF≤5462423; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5495742 : f.WF ≤ 5495742
      ·
        by_cases h_5479513 : f.WF ≤ 5479513
        ·
          by_cases h_5468687 : f.WF ≤ 5468687
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan59 360000000000000000 _ _ gapPlan59_q1 f seed (by change 5462424≤f.WF; omega) (by change f.WF≤5468687; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan59 720000000000000000 _ _ gapPlan59_q2 f seed (by change 5462424≤f.WF; omega) (by change f.WF≤5468687; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5474373 : f.WF ≤ 5474373
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan60 360000000000000000 _ _ gapPlan60_q1 f seed (by change 5468688≤f.WF; omega) (by change f.WF≤5474373; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan60 720000000000000000 _ _ gapPlan60_q2 f seed (by change 5468688≤f.WF; omega) (by change f.WF≤5474373; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan61 360000000000000000 _ _ gapPlan61_q1 f seed (by change 5474374≤f.WF; omega) (by change f.WF≤5479513; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan61 720000000000000000 _ _ gapPlan61_q2 f seed (by change 5474374≤f.WF; omega) (by change f.WF≤5479513; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5488420 : f.WF ≤ 5488420
          ·
            by_cases h_5484183 : f.WF ≤ 5484183
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan62 360000000000000000 _ _ gapPlan62_q1 f seed (by change 5479514≤f.WF; omega) (by change f.WF≤5484183; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan62 720000000000000000 _ _ gapPlan62_q2 f seed (by change 5479514≤f.WF; omega) (by change f.WF≤5484183; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan63 360000000000000000 _ _ gapPlan63_q1 f seed (by change 5484184≤f.WF; omega) (by change f.WF≤5488420; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan63 720000000000000000 _ _ gapPlan63_q2 f seed (by change 5484184≤f.WF; omega) (by change f.WF≤5488420; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5492256 : f.WF ≤ 5492256
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan64 360000000000000000 _ _ gapPlan64_q1 f seed (by change 5488421≤f.WF; omega) (by change f.WF≤5492256; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan64 720000000000000000 _ _ gapPlan64_q2 f seed (by change 5488421≤f.WF; omega) (by change f.WF≤5492256; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan65 360000000000000000 _ _ gapPlan65_q1 f seed (by change 5492257≤f.WF; omega) (by change f.WF≤5495742; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan65 720000000000000000 _ _ gapPlan65_q2 f seed (by change 5492257≤f.WF; omega) (by change f.WF≤5495742; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5506742 : f.WF ≤ 5506742
        ·
          by_cases h_5501797 : f.WF ≤ 5501797
          ·
            by_cases h_5498930 : f.WF ≤ 5498930
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan66 360000000000000000 _ _ gapPlan66_q1 f seed (by change 5495743≤f.WF; omega) (by change f.WF≤5498930; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan66 720000000000000000 _ _ gapPlan66_q2 f seed (by change 5495743≤f.WF; omega) (by change f.WF≤5498930; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan67 360000000000000000 _ _ gapPlan67_q1 f seed (by change 5498931≤f.WF; omega) (by change f.WF≤5501797; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan67 720000000000000000 _ _ gapPlan67_q2 f seed (by change 5498931≤f.WF; omega) (by change f.WF≤5501797; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5504377 : f.WF ≤ 5504377
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan68 360000000000000000 _ _ gapPlan68_q1 f seed (by change 5501798≤f.WF; omega) (by change f.WF≤5504377; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan68 720000000000000000 _ _ gapPlan68_q2 f seed (by change 5501798≤f.WF; omega) (by change f.WF≤5504377; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan69 360000000000000000 _ _ gapPlan69_q1 f seed (by change 5504378≤f.WF; omega) (by change f.WF≤5506742; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan69 720000000000000000 _ _ gapPlan69_q2 f seed (by change 5504378≤f.WF; omega) (by change f.WF≤5506742; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5510800 : f.WF ≤ 5510800
          ·
            by_cases h_5508862 : f.WF ≤ 5508862
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan70 360000000000000000 _ _ gapPlan70_q1 f seed (by change 5506743≤f.WF; omega) (by change f.WF≤5508862; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan70 720000000000000000 _ _ gapPlan70_q2 f seed (by change 5506743≤f.WF; omega) (by change f.WF≤5508862; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan71 360000000000000000 _ _ gapPlan71_q1 f seed (by change 5508863≤f.WF; omega) (by change f.WF≤5510800; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan71 720000000000000000 _ _ gapPlan71_q2 f seed (by change 5508863≤f.WF; omega) (by change f.WF≤5510800; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5512562 : f.WF ≤ 5512562
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan72 360000000000000000 _ _ gapPlan72_q1 f seed (by change 5510801≤f.WF; omega) (by change f.WF≤5512562; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan72 720000000000000000 _ _ gapPlan72_q2 f seed (by change 5510801≤f.WF; omega) (by change f.WF≤5512562; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan73 360000000000000000 _ _ gapPlan73_q1 f seed (by change 5512563≤f.WF; omega) (by change f.WF≤5514134; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan73 720000000000000000 _ _ gapPlan73_q2 f seed (by change 5512563≤f.WF; omega) (by change f.WF≤5514134; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5525925 : f.WF ≤ 5525925
    ·
      by_cases h_5521781 : f.WF ≤ 5521781
      ·
        by_cases h_5518059 : f.WF ≤ 5518059
        ·
          by_cases h_5515580 : f.WF ≤ 5515580
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan74 360000000000000000 _ _ gapPlan74_q1 f seed (by change 5514135≤f.WF; omega) (by change f.WF≤5515580; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan74 720000000000000000 _ _ gapPlan74_q2 f seed (by change 5514135≤f.WF; omega) (by change f.WF≤5515580; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5516890 : f.WF ≤ 5516890
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan75 360000000000000000 _ _ gapPlan75_q1 f seed (by change 5515581≤f.WF; omega) (by change f.WF≤5516890; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan75 720000000000000000 _ _ gapPlan75_q2 f seed (by change 5515581≤f.WF; omega) (by change f.WF≤5516890; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan76 360000000000000000 _ _ gapPlan76_q1 f seed (by change 5516891≤f.WF; omega) (by change f.WF≤5518059; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan76 720000000000000000 _ _ gapPlan76_q2 f seed (by change 5516891≤f.WF; omega) (by change f.WF≤5518059; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5520096 : f.WF ≤ 5520096
          ·
            by_cases h_5519120 : f.WF ≤ 5519120
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan77 360000000000000000 _ _ gapPlan77_q1 f seed (by change 5518060≤f.WF; omega) (by change f.WF≤5519120; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan77 720000000000000000 _ _ gapPlan77_q2 f seed (by change 5518060≤f.WF; omega) (by change f.WF≤5519120; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan78 360000000000000000 _ _ gapPlan78_q1 f seed (by change 5519121≤f.WF; omega) (by change f.WF≤5520096; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan78 720000000000000000 _ _ gapPlan78_q2 f seed (by change 5519121≤f.WF; omega) (by change f.WF≤5520096; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5520973 : f.WF ≤ 5520973
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan79 360000000000000000 _ _ gapPlan79_q1 f seed (by change 5520097≤f.WF; omega) (by change f.WF≤5520973; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan79 720000000000000000 _ _ gapPlan79_q2 f seed (by change 5520097≤f.WF; omega) (by change f.WF≤5520973; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan80 360000000000000000 _ _ gapPlan80_q1 f seed (by change 5520974≤f.WF; omega) (by change f.WF≤5521781; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan80 720000000000000000 _ _ gapPlan80_q2 f seed (by change 5520974≤f.WF; omega) (by change f.WF≤5521781; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5524246 : f.WF ≤ 5524246
        ·
          by_cases h_5523129 : f.WF ≤ 5523129
          ·
            by_cases h_5522496 : f.WF ≤ 5522496
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan81 360000000000000000 _ _ gapPlan81_q1 f seed (by change 5521782≤f.WF; omega) (by change f.WF≤5522496; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan81 720000000000000000 _ _ gapPlan81_q2 f seed (by change 5521782≤f.WF; omega) (by change f.WF≤5522496; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan82 360000000000000000 _ _ gapPlan82_q1 f seed (by change 5522497≤f.WF; omega) (by change f.WF≤5523129; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan82 720000000000000000 _ _ gapPlan82_q2 f seed (by change 5522497≤f.WF; omega) (by change f.WF≤5523129; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5523711 : f.WF ≤ 5523711
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan83 360000000000000000 _ _ gapPlan83_q1 f seed (by change 5523130≤f.WF; omega) (by change f.WF≤5523711; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan83 720000000000000000 _ _ gapPlan83_q2 f seed (by change 5523130≤f.WF; omega) (by change f.WF≤5523711; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan84 360000000000000000 _ _ gapPlan84_q1 f seed (by change 5523712≤f.WF; omega) (by change f.WF≤5524246; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan84 720000000000000000 _ _ gapPlan84_q2 f seed (by change 5523712≤f.WF; omega) (by change f.WF≤5524246; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5525158 : f.WF ≤ 5525158
          ·
            by_cases h_5524725 : f.WF ≤ 5524725
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan85 360000000000000000 _ _ gapPlan85_q1 f seed (by change 5524247≤f.WF; omega) (by change f.WF≤5524725; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan85 720000000000000000 _ _ gapPlan85_q2 f seed (by change 5524247≤f.WF; omega) (by change f.WF≤5524725; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan86 360000000000000000 _ _ gapPlan86_q1 f seed (by change 5524726≤f.WF; omega) (by change f.WF≤5525158; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan86 720000000000000000 _ _ gapPlan86_q2 f seed (by change 5524726≤f.WF; omega) (by change f.WF≤5525158; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5525557 : f.WF ≤ 5525557
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan87 360000000000000000 _ _ gapPlan87_q1 f seed (by change 5525159≤f.WF; omega) (by change f.WF≤5525557; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan87 720000000000000000 _ _ gapPlan87_q2 f seed (by change 5525159≤f.WF; omega) (by change f.WF≤5525557; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan88 360000000000000000 _ _ gapPlan88_q1 f seed (by change 5525558≤f.WF; omega) (by change f.WF≤5525925; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan88 720000000000000000 _ _ gapPlan88_q2 f seed (by change 5525558≤f.WF; omega) (by change f.WF≤5525925; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5533135 : f.WF ≤ 5533135
      ·
        by_cases h_5527465 : f.WF ≤ 5527465
        ·
          by_cases h_5526576 : f.WF ≤ 5526576
          ·
            by_cases h_5526264 : f.WF ≤ 5526264
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan89 360000000000000000 _ _ gapPlan89_q1 f seed (by change 5525926≤f.WF; omega) (by change f.WF≤5526264; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan89 720000000000000000 _ _ gapPlan89_q2 f seed (by change 5525926≤f.WF; omega) (by change f.WF≤5526264; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan90 360000000000000000 _ _ gapPlan90_q1 f seed (by change 5526265≤f.WF; omega) (by change f.WF≤5526576; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan90 720000000000000000 _ _ gapPlan90_q2 f seed (by change 5526265≤f.WF; omega) (by change f.WF≤5526576; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5526940 : f.WF ≤ 5526940
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan91 360000000000000000 _ _ gapPlan91_q1 f seed (by change 5526577≤f.WF; omega) (by change f.WF≤5526940; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan91 720000000000000000 _ _ gapPlan91_q2 f seed (by change 5526577≤f.WF; omega) (by change f.WF≤5526940; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan92 360000000000000000 _ _ gapPlan92_q1 f seed (by change 5526941≤f.WF; omega) (by change f.WF≤5527465; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan92 720000000000000000 _ _ gapPlan92_q2 f seed (by change 5526941≤f.WF; omega) (by change f.WF≤5527465; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5529309 : f.WF ≤ 5529309
          ·
            by_cases h_5528221 : f.WF ≤ 5528221
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan93 360000000000000000 _ _ gapPlan93_q1 f seed (by change 5527466≤f.WF; omega) (by change f.WF≤5528221; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan93 720000000000000000 _ _ gapPlan93_q2 f seed (by change 5527466≤f.WF; omega) (by change f.WF≤5528221; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan94 360000000000000000 _ _ gapPlan94_q1 f seed (by change 5528222≤f.WF; omega) (by change f.WF≤5529309; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan94 720000000000000000 _ _ gapPlan94_q2 f seed (by change 5528222≤f.WF; omega) (by change f.WF≤5529309; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5530877 : f.WF ≤ 5530877
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan95 360000000000000000 _ _ gapPlan95_q1 f seed (by change 5529310≤f.WF; omega) (by change f.WF≤5530877; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan95 720000000000000000 _ _ gapPlan95_q2 f seed (by change 5529310≤f.WF; omega) (by change f.WF≤5530877; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan96 360000000000000000 _ _ gapPlan96_q1 f seed (by change 5530878≤f.WF; omega) (by change f.WF≤5533135; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan96 720000000000000000 _ _ gapPlan96_q2 f seed (by change 5530878≤f.WF; omega) (by change f.WF≤5533135; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5557546 : f.WF ≤ 5557546
        ·
          by_cases h_5541071 : f.WF ≤ 5541071
          ·
            by_cases h_5536387 : f.WF ≤ 5536387
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan97 360000000000000000 _ _ gapPlan97_q1 f seed (by change 5533136≤f.WF; omega) (by change f.WF≤5536387; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan97 720000000000000000 _ _ gapPlan97_q2 f seed (by change 5533136≤f.WF; omega) (by change f.WF≤5536387; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan98 360000000000000000 _ _ gapPlan98_q1 f seed (by change 5536388≤f.WF; omega) (by change f.WF≤5541071; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan98 720000000000000000 _ _ gapPlan98_q2 f seed (by change 5536388≤f.WF; omega) (by change f.WF≤5541071; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5547820 : f.WF ≤ 5547820
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan99 360000000000000000 _ _ gapPlan99_q1 f seed (by change 5541072≤f.WF; omega) (by change f.WF≤5547820; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan99 720000000000000000 _ _ gapPlan99_q2 f seed (by change 5541072≤f.WF; omega) (by change f.WF≤5547820; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan100 360000000000000000 _ _ gapPlan100_q1 f seed (by change 5547821≤f.WF; omega) (by change f.WF≤5557546; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan100 720000000000000000 _ _ gapPlan100_q2 f seed (by change 5547821≤f.WF; omega) (by change f.WF≤5557546; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5692018 : f.WF ≤ 5692018
          ·
            by_cases h_5602017 : f.WF ≤ 5602017
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan101 360000000000000000 _ _ gapPlan101_q1 f seed (by change 5557547≤f.WF; omega) (by change f.WF≤5602017; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan101 720000000000000000 _ _ gapPlan101_q2 f seed (by change 5557547≤f.WF; omega) (by change f.WF≤5602017; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan102 360000000000000000 _ _ gapPlan102_q1 f seed (by change 5602018≤f.WF; omega) (by change f.WF≤5692018; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan102 720000000000000000 _ _ gapPlan102_q2 f seed (by change 5602018≤f.WF; omega) (by change f.WF≤5692018; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5782019 : f.WF ≤ 5782019
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan103 360000000000000000 _ _ gapPlan103_q1 f seed (by change 5692019≤f.WF; omega) (by change f.WF≤5782019; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan103 720000000000000000 _ _ gapPlan103_q2 f seed (by change 5692019≤f.WF; omega) (by change f.WF≤5782019; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan104 360000000000000000 _ _ gapPlan104_q1 f seed (by change 5782020≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan104 720000000000000000 _ _ gapPlan104_q2 f seed (by change 5782020≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap

theorem band2OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 22423)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481546 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 33500 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 8000 := by
  by_cases h_5514134 : f.WF ≤ 5514134
  ·
    by_cases h_5462423 : f.WF ≤ 5462423
    ·
      by_cases h_5381845 : f.WF ≤ 5381845
      ·
        by_cases h_5309718 : f.WF ≤ 5309718
        ·
          by_cases h_5258743 : f.WF ≤ 5258743
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan44 _ _ gapPlan44_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5258743; omega) ncap S Az deg onF many agree forced gap).trans gapPlan44_deg
          ·
            by_cases h_5285753 : f.WF ≤ 5285753
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan45 _ _ gapPlan45_q1 (by decide) f lift seed (by change 5258744≤f.WF; omega) (by change f.WF≤5285753; omega) ncap S Az deg onF many agree forced gap).trans gapPlan45_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan46 _ _ gapPlan46_q1 (by decide) f lift seed (by change 5285754≤f.WF; omega) (by change f.WF≤5309718; omega) ncap S Az deg onF many agree forced gap).trans gapPlan46_deg
        ·
          by_cases h_5349613 : f.WF ≤ 5349613
          ·
            by_cases h_5330908 : f.WF ≤ 5330908
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan47 _ _ gapPlan47_q1 (by decide) f lift seed (by change 5309719≤f.WF; omega) (by change f.WF≤5330908; omega) ncap S Az deg onF many agree forced gap).trans gapPlan47_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan48 _ _ gapPlan48_q1 (by decide) f lift seed (by change 5330909≤f.WF; omega) (by change f.WF≤5349613; omega) ncap S Az deg onF many agree forced gap).trans gapPlan48_deg
          ·
            by_cases h_5366493 : f.WF ≤ 5366493
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan49 _ _ gapPlan49_q1 (by decide) f lift seed (by change 5349614≤f.WF; omega) (by change f.WF≤5366493; omega) ncap S Az deg onF many agree forced gap).trans gapPlan49_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan50 _ _ gapPlan50_q1 (by decide) f lift seed (by change 5366494≤f.WF; omega) (by change f.WF≤5381845; omega) ncap S Az deg onF many agree forced gap).trans gapPlan50_deg
      ·
        by_cases h_5430190 : f.WF ≤ 5430190
        ·
          by_cases h_5408436 : f.WF ≤ 5408436
          ·
            by_cases h_5395787 : f.WF ≤ 5395787
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan51 _ _ gapPlan51_q1 (by decide) f lift seed (by change 5381846≤f.WF; omega) (by change f.WF≤5395787; omega) ncap S Az deg onF many agree forced gap).trans gapPlan51_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan52 _ _ gapPlan52_q1 (by decide) f lift seed (by change 5395788≤f.WF; omega) (by change f.WF≤5408436; omega) ncap S Az deg onF many agree forced gap).trans gapPlan52_deg
          ·
            by_cases h_5419847 : f.WF ≤ 5419847
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan53 _ _ gapPlan53_q1 (by decide) f lift seed (by change 5408437≤f.WF; omega) (by change f.WF≤5419847; omega) ncap S Az deg onF many agree forced gap).trans gapPlan53_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan54 _ _ gapPlan54_q1 (by decide) f lift seed (by change 5419848≤f.WF; omega) (by change f.WF≤5430190; omega) ncap S Az deg onF many agree forced gap).trans gapPlan54_deg
        ·
          by_cases h_5447949 : f.WF ≤ 5447949
          ·
            by_cases h_5439542 : f.WF ≤ 5439542
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan55 _ _ gapPlan55_q1 (by decide) f lift seed (by change 5430191≤f.WF; omega) (by change f.WF≤5439542; omega) ncap S Az deg onF many agree forced gap).trans gapPlan55_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan56 _ _ gapPlan56_q1 (by decide) f lift seed (by change 5439543≤f.WF; omega) (by change f.WF≤5447949; omega) ncap S Az deg onF many agree forced gap).trans gapPlan56_deg
          ·
            by_cases h_5455560 : f.WF ≤ 5455560
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan57 _ _ gapPlan57_q1 (by decide) f lift seed (by change 5447950≤f.WF; omega) (by change f.WF≤5455560; omega) ncap S Az deg onF many agree forced gap).trans gapPlan57_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan58 _ _ gapPlan58_q1 (by decide) f lift seed (by change 5455561≤f.WF; omega) (by change f.WF≤5462423; omega) ncap S Az deg onF many agree forced gap).trans gapPlan58_deg
    ·
      by_cases h_5495742 : f.WF ≤ 5495742
      ·
        by_cases h_5479513 : f.WF ≤ 5479513
        ·
          by_cases h_5468687 : f.WF ≤ 5468687
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan59 _ _ gapPlan59_q1 (by decide) f lift seed (by change 5462424≤f.WF; omega) (by change f.WF≤5468687; omega) ncap S Az deg onF many agree forced gap).trans gapPlan59_deg
          ·
            by_cases h_5474373 : f.WF ≤ 5474373
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan60 _ _ gapPlan60_q1 (by decide) f lift seed (by change 5468688≤f.WF; omega) (by change f.WF≤5474373; omega) ncap S Az deg onF many agree forced gap).trans gapPlan60_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan61 _ _ gapPlan61_q1 (by decide) f lift seed (by change 5474374≤f.WF; omega) (by change f.WF≤5479513; omega) ncap S Az deg onF many agree forced gap).trans gapPlan61_deg
        ·
          by_cases h_5488420 : f.WF ≤ 5488420
          ·
            by_cases h_5484183 : f.WF ≤ 5484183
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan62 _ _ gapPlan62_q1 (by decide) f lift seed (by change 5479514≤f.WF; omega) (by change f.WF≤5484183; omega) ncap S Az deg onF many agree forced gap).trans gapPlan62_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan63 _ _ gapPlan63_q1 (by decide) f lift seed (by change 5484184≤f.WF; omega) (by change f.WF≤5488420; omega) ncap S Az deg onF many agree forced gap).trans gapPlan63_deg
          ·
            by_cases h_5492256 : f.WF ≤ 5492256
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan64 _ _ gapPlan64_q1 (by decide) f lift seed (by change 5488421≤f.WF; omega) (by change f.WF≤5492256; omega) ncap S Az deg onF many agree forced gap).trans gapPlan64_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan65 _ _ gapPlan65_q1 (by decide) f lift seed (by change 5492257≤f.WF; omega) (by change f.WF≤5495742; omega) ncap S Az deg onF many agree forced gap).trans gapPlan65_deg
      ·
        by_cases h_5506742 : f.WF ≤ 5506742
        ·
          by_cases h_5501797 : f.WF ≤ 5501797
          ·
            by_cases h_5498930 : f.WF ≤ 5498930
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan66 _ _ gapPlan66_q1 (by decide) f lift seed (by change 5495743≤f.WF; omega) (by change f.WF≤5498930; omega) ncap S Az deg onF many agree forced gap).trans gapPlan66_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan67 _ _ gapPlan67_q1 (by decide) f lift seed (by change 5498931≤f.WF; omega) (by change f.WF≤5501797; omega) ncap S Az deg onF many agree forced gap).trans gapPlan67_deg
          ·
            by_cases h_5504377 : f.WF ≤ 5504377
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan68 _ _ gapPlan68_q1 (by decide) f lift seed (by change 5501798≤f.WF; omega) (by change f.WF≤5504377; omega) ncap S Az deg onF many agree forced gap).trans gapPlan68_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan69 _ _ gapPlan69_q1 (by decide) f lift seed (by change 5504378≤f.WF; omega) (by change f.WF≤5506742; omega) ncap S Az deg onF many agree forced gap).trans gapPlan69_deg
        ·
          by_cases h_5510800 : f.WF ≤ 5510800
          ·
            by_cases h_5508862 : f.WF ≤ 5508862
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan70 _ _ gapPlan70_q1 (by decide) f lift seed (by change 5506743≤f.WF; omega) (by change f.WF≤5508862; omega) ncap S Az deg onF many agree forced gap).trans gapPlan70_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan71 _ _ gapPlan71_q1 (by decide) f lift seed (by change 5508863≤f.WF; omega) (by change f.WF≤5510800; omega) ncap S Az deg onF many agree forced gap).trans gapPlan71_deg
          ·
            by_cases h_5512562 : f.WF ≤ 5512562
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan72 _ _ gapPlan72_q1 (by decide) f lift seed (by change 5510801≤f.WF; omega) (by change f.WF≤5512562; omega) ncap S Az deg onF many agree forced gap).trans gapPlan72_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan73 _ _ gapPlan73_q1 (by decide) f lift seed (by change 5512563≤f.WF; omega) (by change f.WF≤5514134; omega) ncap S Az deg onF many agree forced gap).trans gapPlan73_deg
  ·
    by_cases h_5525925 : f.WF ≤ 5525925
    ·
      by_cases h_5521781 : f.WF ≤ 5521781
      ·
        by_cases h_5518059 : f.WF ≤ 5518059
        ·
          by_cases h_5515580 : f.WF ≤ 5515580
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan74 _ _ gapPlan74_q1 (by decide) f lift seed (by change 5514135≤f.WF; omega) (by change f.WF≤5515580; omega) ncap S Az deg onF many agree forced gap).trans gapPlan74_deg
          ·
            by_cases h_5516890 : f.WF ≤ 5516890
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan75 _ _ gapPlan75_q1 (by decide) f lift seed (by change 5515581≤f.WF; omega) (by change f.WF≤5516890; omega) ncap S Az deg onF many agree forced gap).trans gapPlan75_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan76 _ _ gapPlan76_q1 (by decide) f lift seed (by change 5516891≤f.WF; omega) (by change f.WF≤5518059; omega) ncap S Az deg onF many agree forced gap).trans gapPlan76_deg
        ·
          by_cases h_5520096 : f.WF ≤ 5520096
          ·
            by_cases h_5519120 : f.WF ≤ 5519120
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan77 _ _ gapPlan77_q1 (by decide) f lift seed (by change 5518060≤f.WF; omega) (by change f.WF≤5519120; omega) ncap S Az deg onF many agree forced gap).trans gapPlan77_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan78 _ _ gapPlan78_q1 (by decide) f lift seed (by change 5519121≤f.WF; omega) (by change f.WF≤5520096; omega) ncap S Az deg onF many agree forced gap).trans gapPlan78_deg
          ·
            by_cases h_5520973 : f.WF ≤ 5520973
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan79 _ _ gapPlan79_q1 (by decide) f lift seed (by change 5520097≤f.WF; omega) (by change f.WF≤5520973; omega) ncap S Az deg onF many agree forced gap).trans gapPlan79_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan80 _ _ gapPlan80_q1 (by decide) f lift seed (by change 5520974≤f.WF; omega) (by change f.WF≤5521781; omega) ncap S Az deg onF many agree forced gap).trans gapPlan80_deg
      ·
        by_cases h_5524246 : f.WF ≤ 5524246
        ·
          by_cases h_5523129 : f.WF ≤ 5523129
          ·
            by_cases h_5522496 : f.WF ≤ 5522496
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan81 _ _ gapPlan81_q1 (by decide) f lift seed (by change 5521782≤f.WF; omega) (by change f.WF≤5522496; omega) ncap S Az deg onF many agree forced gap).trans gapPlan81_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan82 _ _ gapPlan82_q1 (by decide) f lift seed (by change 5522497≤f.WF; omega) (by change f.WF≤5523129; omega) ncap S Az deg onF many agree forced gap).trans gapPlan82_deg
          ·
            by_cases h_5523711 : f.WF ≤ 5523711
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan83 _ _ gapPlan83_q1 (by decide) f lift seed (by change 5523130≤f.WF; omega) (by change f.WF≤5523711; omega) ncap S Az deg onF many agree forced gap).trans gapPlan83_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan84 _ _ gapPlan84_q1 (by decide) f lift seed (by change 5523712≤f.WF; omega) (by change f.WF≤5524246; omega) ncap S Az deg onF many agree forced gap).trans gapPlan84_deg
        ·
          by_cases h_5525158 : f.WF ≤ 5525158
          ·
            by_cases h_5524725 : f.WF ≤ 5524725
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan85 _ _ gapPlan85_q1 (by decide) f lift seed (by change 5524247≤f.WF; omega) (by change f.WF≤5524725; omega) ncap S Az deg onF many agree forced gap).trans gapPlan85_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan86 _ _ gapPlan86_q1 (by decide) f lift seed (by change 5524726≤f.WF; omega) (by change f.WF≤5525158; omega) ncap S Az deg onF many agree forced gap).trans gapPlan86_deg
          ·
            by_cases h_5525557 : f.WF ≤ 5525557
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan87 _ _ gapPlan87_q1 (by decide) f lift seed (by change 5525159≤f.WF; omega) (by change f.WF≤5525557; omega) ncap S Az deg onF many agree forced gap).trans gapPlan87_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan88 _ _ gapPlan88_q1 (by decide) f lift seed (by change 5525558≤f.WF; omega) (by change f.WF≤5525925; omega) ncap S Az deg onF many agree forced gap).trans gapPlan88_deg
    ·
      by_cases h_5533135 : f.WF ≤ 5533135
      ·
        by_cases h_5527465 : f.WF ≤ 5527465
        ·
          by_cases h_5526576 : f.WF ≤ 5526576
          ·
            by_cases h_5526264 : f.WF ≤ 5526264
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan89 _ _ gapPlan89_q1 (by decide) f lift seed (by change 5525926≤f.WF; omega) (by change f.WF≤5526264; omega) ncap S Az deg onF many agree forced gap).trans gapPlan89_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan90 _ _ gapPlan90_q1 (by decide) f lift seed (by change 5526265≤f.WF; omega) (by change f.WF≤5526576; omega) ncap S Az deg onF many agree forced gap).trans gapPlan90_deg
          ·
            by_cases h_5526940 : f.WF ≤ 5526940
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan91 _ _ gapPlan91_q1 (by decide) f lift seed (by change 5526577≤f.WF; omega) (by change f.WF≤5526940; omega) ncap S Az deg onF many agree forced gap).trans gapPlan91_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan92 _ _ gapPlan92_q1 (by decide) f lift seed (by change 5526941≤f.WF; omega) (by change f.WF≤5527465; omega) ncap S Az deg onF many agree forced gap).trans gapPlan92_deg
        ·
          by_cases h_5529309 : f.WF ≤ 5529309
          ·
            by_cases h_5528221 : f.WF ≤ 5528221
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan93 _ _ gapPlan93_q1 (by decide) f lift seed (by change 5527466≤f.WF; omega) (by change f.WF≤5528221; omega) ncap S Az deg onF many agree forced gap).trans gapPlan93_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan94 _ _ gapPlan94_q1 (by decide) f lift seed (by change 5528222≤f.WF; omega) (by change f.WF≤5529309; omega) ncap S Az deg onF many agree forced gap).trans gapPlan94_deg
          ·
            by_cases h_5530877 : f.WF ≤ 5530877
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan95 _ _ gapPlan95_q1 (by decide) f lift seed (by change 5529310≤f.WF; omega) (by change f.WF≤5530877; omega) ncap S Az deg onF many agree forced gap).trans gapPlan95_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan96 _ _ gapPlan96_q1 (by decide) f lift seed (by change 5530878≤f.WF; omega) (by change f.WF≤5533135; omega) ncap S Az deg onF many agree forced gap).trans gapPlan96_deg
      ·
        by_cases h_5557546 : f.WF ≤ 5557546
        ·
          by_cases h_5541071 : f.WF ≤ 5541071
          ·
            by_cases h_5536387 : f.WF ≤ 5536387
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan97 _ _ gapPlan97_q1 (by decide) f lift seed (by change 5533136≤f.WF; omega) (by change f.WF≤5536387; omega) ncap S Az deg onF many agree forced gap).trans gapPlan97_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan98 _ _ gapPlan98_q1 (by decide) f lift seed (by change 5536388≤f.WF; omega) (by change f.WF≤5541071; omega) ncap S Az deg onF many agree forced gap).trans gapPlan98_deg
          ·
            by_cases h_5547820 : f.WF ≤ 5547820
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan99 _ _ gapPlan99_q1 (by decide) f lift seed (by change 5541072≤f.WF; omega) (by change f.WF≤5547820; omega) ncap S Az deg onF many agree forced gap).trans gapPlan99_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan100 _ _ gapPlan100_q1 (by decide) f lift seed (by change 5547821≤f.WF; omega) (by change f.WF≤5557546; omega) ncap S Az deg onF many agree forced gap).trans gapPlan100_deg
        ·
          by_cases h_5692018 : f.WF ≤ 5692018
          ·
            by_cases h_5602017 : f.WF ≤ 5602017
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan101 _ _ gapPlan101_q1 (by decide) f lift seed (by change 5557547≤f.WF; omega) (by change f.WF≤5602017; omega) ncap S Az deg onF many agree forced gap).trans gapPlan101_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan102 _ _ gapPlan102_q1 (by decide) f lift seed (by change 5602018≤f.WF; omega) (by change f.WF≤5692018; omega) ncap S Az deg onF many agree forced gap).trans gapPlan102_deg
          ·
            by_cases h_5782019 : f.WF ≤ 5782019
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan103 _ _ gapPlan103_q1 (by decide) f lift seed (by change 5692019≤f.WF; omega) (by change f.WF≤5782019; omega) ncap S Az deg onF many agree forced gap).trans gapPlan103_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan104 _ _ gapPlan104_q1 (by decide) f lift seed (by change 5782020≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S Az deg onF many agree forced gap).trans gapPlan104_deg

end ProximityPrize.SubmissionBinaryLower.B6412GapBank
