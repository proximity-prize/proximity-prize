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
    (low : 5242874≤f.WF) (high : f.WF≤5430000)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤19839)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481707≤(Az z).card)
    (complete : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤499990000000000000*q := by
  have agree (z : K) (hz : z∈S) (i : I) (hi : i∈Az z) := (complete z hz i).mp hi
  by_cases h_5402455 : f.WF ≤ 5402455
  ·
    by_cases h_5353465 : f.WF ≤ 5353465
    ·
      by_cases h_5304313 : f.WF ≤ 5304313
      ·
        by_cases h_5275641 : f.WF ≤ 5275641
        ·
          by_cases h_5259257 : f.WF ≤ 5259257
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan0 499990000000000000 _ _ gapPlan0_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan0 999980000000000000 _ _ gapPlan0_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan1 499990000000000000 _ _ gapPlan1_q1 f seed (by change 5259258≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan1 999980000000000000 _ _ gapPlan1_q2 f seed (by change 5259258≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5292025 : f.WF ≤ 5292025
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan2 499990000000000000 _ _ gapPlan2_q1 f seed (by change 5275642≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan2 999980000000000000 _ _ gapPlan2_q2 f seed (by change 5275642≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan3 499990000000000000 _ _ gapPlan3_q1 f seed (by change 5292026≤f.WF; omega) (by change f.WF≤5304313; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan3 999980000000000000 _ _ gapPlan3_q2 f seed (by change 5292026≤f.WF; omega) (by change f.WF≤5304313; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5328889 : f.WF ≤ 5328889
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
      by_cases h_5382137 : f.WF ≤ 5382137
      ·
        by_cases h_5369849 : f.WF ≤ 5369849
        ·
          by_cases h_5361657 : f.WF ≤ 5361657
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan9 499990000000000000 _ _ gapPlan9_q1 f seed (by change 5353466≤f.WF; omega) (by change f.WF≤5361657; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan9 999980000000000000 _ _ gapPlan9_q2 f seed (by change 5353466≤f.WF; omega) (by change f.WF≤5361657; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan10 499990000000000000 _ _ gapPlan10_q1 f seed (by change 5361658≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan10 999980000000000000 _ _ gapPlan10_q2 f seed (by change 5361658≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5375993 : f.WF ≤ 5375993
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan11 499990000000000000 _ _ gapPlan11_q1 f seed (by change 5369850≤f.WF; omega) (by change f.WF≤5375993; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan11 999980000000000000 _ _ gapPlan11_q2 f seed (by change 5369850≤f.WF; omega) (by change f.WF≤5375993; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan12 499990000000000000 _ _ gapPlan12_q1 f seed (by change 5375994≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan12 999980000000000000 _ _ gapPlan12_q2 f seed (by change 5375994≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5390329 : f.WF ≤ 5390329
        ·
          by_cases h_5386233 : f.WF ≤ 5386233
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan13 499990000000000000 _ _ gapPlan13_q1 f seed (by change 5382138≤f.WF; omega) (by change f.WF≤5386233; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan13 999980000000000000 _ _ gapPlan13_q2 f seed (by change 5382138≤f.WF; omega) (by change f.WF≤5386233; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan14 499990000000000000 _ _ gapPlan14_q1 f seed (by change 5386234≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan14 999980000000000000 _ _ gapPlan14_q2 f seed (by change 5386234≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5394425 : f.WF ≤ 5394425
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan15 499990000000000000 _ _ gapPlan15_q1 f seed (by change 5390330≤f.WF; omega) (by change f.WF≤5394425; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan15 999980000000000000 _ _ gapPlan15_q2 f seed (by change 5390330≤f.WF; omega) (by change f.WF≤5394425; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5398521 : f.WF ≤ 5398521
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan16 499990000000000000 _ _ gapPlan16_q1 f seed (by change 5394426≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan16 999980000000000000 _ _ gapPlan16_q2 f seed (by change 5394426≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · by_cases hSlice_5400488 : f.WF ≤ 5400488
                · exact labels_of_ticket (Or.inl rfl) gapPlan17_part0 499990000000000000 _ _ gapPlan17_part0_q1 f seed (by change 5398522≤f.WF; omega) (by change f.WF≤5400488; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inl rfl) gapPlan17_part1 499990000000000000 _ _ gapPlan17_part1_q1 f seed (by change 5400489≤f.WF; omega) (by change f.WF≤5402455; omega) ncap S P Az deg onF many agree bad forced gap
              · by_cases hSlice_5400488 : f.WF ≤ 5400488
                · exact labels_of_ticket (Or.inr rfl) gapPlan17_part0 999980000000000000 _ _ gapPlan17_part0_q2 f seed (by change 5398522≤f.WF; omega) (by change f.WF≤5400488; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) gapPlan17_part1 999980000000000000 _ _ gapPlan17_part1_q2 f seed (by change 5400489≤f.WF; omega) (by change f.WF≤5402455; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5421716 : f.WF ≤ 5421716
    ·
      by_cases h_5413852 : f.WF ≤ 5413852
      ·
        by_cases h_5408910 : f.WF ≤ 5408910
        ·
          by_cases h_5405898 : f.WF ≤ 5405898
          ·
            rcases hq with rfl|rfl
            · exact labels_of_split (Or.inl rfl) gapPlan18 gapPlan18_hi gapPlan18_q1 gapPlan18_hi_q1 gapPlan18_wit1 gapPlan18_allow1 rfl rfl f seed (by change 5402456≤f.WF; omega) (by change f.WF≤5405898; omega) ncap S P Az deg onF many complete bad forced gap
            · exact labels_of_split (Or.inr rfl) gapPlan18 gapPlan18_hi gapPlan18_q2 gapPlan18_hi_q2 gapPlan18_wit2 gapPlan18_allow2 rfl rfl f seed (by change 5402456≤f.WF; omega) (by change f.WF≤5405898; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_split (Or.inl rfl) gapPlan19 gapPlan19_hi gapPlan19_q1 gapPlan19_hi_q1 gapPlan19_wit1 gapPlan19_allow1 rfl rfl f seed (by change 5405899≤f.WF; omega) (by change f.WF≤5408910; omega) ncap S P Az deg onF many complete bad forced gap
            · exact labels_of_split (Or.inr rfl) gapPlan19 gapPlan19_hi gapPlan19_q2 gapPlan19_hi_q2 gapPlan19_wit2 gapPlan19_allow2 rfl rfl f seed (by change 5405899≤f.WF; omega) (by change f.WF≤5408910; omega) ncap S P Az deg onF many complete bad forced gap
        ·
          by_cases h_5411546 : f.WF ≤ 5411546
          ·
            rcases hq with rfl|rfl
            · exact labels_of_split (Or.inl rfl) gapPlan20 gapPlan20_hi gapPlan20_q1 gapPlan20_hi_q1 gapPlan20_wit1 gapPlan20_allow1 rfl rfl f seed (by change 5408911≤f.WF; omega) (by change f.WF≤5411546; omega) ncap S P Az deg onF many complete bad forced gap
            · exact labels_of_split (Or.inr rfl) gapPlan20 gapPlan20_hi gapPlan20_q2 gapPlan20_hi_q2 gapPlan20_wit2 gapPlan20_allow2 rfl rfl f seed (by change 5408911≤f.WF; omega) (by change f.WF≤5411546; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_split (Or.inl rfl) gapPlan21 gapPlan21_hi gapPlan21_q1 gapPlan21_hi_q1 gapPlan21_wit1 gapPlan21_allow1 rfl rfl f seed (by change 5411547≤f.WF; omega) (by change f.WF≤5413852; omega) ncap S P Az deg onF many complete bad forced gap
            · exact labels_of_split (Or.inr rfl) gapPlan21 gapPlan21_hi gapPlan21_q2 gapPlan21_hi_q2 gapPlan21_wit2 gapPlan21_allow2 rfl rfl f seed (by change 5411547≤f.WF; omega) (by change f.WF≤5413852; omega) ncap S P Az deg onF many complete bad forced gap
      ·
        by_cases h_5417636 : f.WF ≤ 5417636
        ·
          by_cases h_5415870 : f.WF ≤ 5415870
          ·
            rcases hq with rfl|rfl
            · exact labels_of_split (Or.inl rfl) gapPlan22 gapPlan22_hi gapPlan22_q1 gapPlan22_hi_q1 gapPlan22_wit1 gapPlan22_allow1 rfl rfl f seed (by change 5413853≤f.WF; omega) (by change f.WF≤5415870; omega) ncap S P Az deg onF many complete bad forced gap
            · exact labels_of_split (Or.inr rfl) gapPlan22 gapPlan22_hi gapPlan22_q2 gapPlan22_hi_q2 gapPlan22_wit2 gapPlan22_allow2 rfl rfl f seed (by change 5413853≤f.WF; omega) (by change f.WF≤5415870; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_split (Or.inl rfl) gapPlan23 gapPlan23_hi gapPlan23_q1 gapPlan23_hi_q1 gapPlan23_wit1 gapPlan23_allow1 rfl rfl f seed (by change 5415871≤f.WF; omega) (by change f.WF≤5417636; omega) ncap S P Az deg onF many complete bad forced gap
            · exact labels_of_split (Or.inr rfl) gapPlan23 gapPlan23_hi gapPlan23_q2 gapPlan23_hi_q2 gapPlan23_wit2 gapPlan23_allow2 rfl rfl f seed (by change 5415871≤f.WF; omega) (by change f.WF≤5417636; omega) ncap S P Az deg onF many complete bad forced gap
        ·
          by_cases h_5419181 : f.WF ≤ 5419181
          ·
            rcases hq with rfl|rfl
            · exact labels_of_split (Or.inl rfl) gapPlan24 gapPlan24_hi gapPlan24_q1 gapPlan24_hi_q1 gapPlan24_wit1 gapPlan24_allow1 rfl rfl f seed (by change 5417637≤f.WF; omega) (by change f.WF≤5419181; omega) ncap S P Az deg onF many complete bad forced gap
            · exact labels_of_split (Or.inr rfl) gapPlan24 gapPlan24_hi gapPlan24_q2 gapPlan24_hi_q2 gapPlan24_wit2 gapPlan24_allow2 rfl rfl f seed (by change 5417637≤f.WF; omega) (by change f.WF≤5419181; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            by_cases h_5420533 : f.WF ≤ 5420533
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan25 gapPlan25_hi gapPlan25_q1 gapPlan25_hi_q1 gapPlan25_wit1 gapPlan25_allow1 rfl rfl f seed (by change 5419182≤f.WF; omega) (by change f.WF≤5420533; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan25 gapPlan25_hi gapPlan25_q2 gapPlan25_hi_q2 gapPlan25_wit2 gapPlan25_allow2 rfl rfl f seed (by change 5419182≤f.WF; omega) (by change f.WF≤5420533; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan26 gapPlan26_hi gapPlan26_q1 gapPlan26_hi_q1 gapPlan26_wit1 gapPlan26_allow1 rfl rfl f seed (by change 5420534≤f.WF; omega) (by change f.WF≤5421716; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan26 gapPlan26_hi gapPlan26_q2 gapPlan26_hi_q2 gapPlan26_wit2 gapPlan26_allow2 rfl rfl f seed (by change 5420534≤f.WF; omega) (by change f.WF≤5421716; omega) ncap S P Az deg onF many complete bad forced gap
    ·
      by_cases h_5426133 : f.WF ≤ 5426133
      ·
        by_cases h_5423657 : f.WF ≤ 5423657
        ·
          by_cases h_5422751 : f.WF ≤ 5422751
          ·
            rcases hq with rfl|rfl
            · exact labels_of_split (Or.inl rfl) gapPlan27 gapPlan27_hi gapPlan27_q1 gapPlan27_hi_q1 gapPlan27_wit1 gapPlan27_allow1 rfl rfl f seed (by change 5421717≤f.WF; omega) (by change f.WF≤5422751; omega) ncap S P Az deg onF many complete bad forced gap
            · exact labels_of_split (Or.inr rfl) gapPlan27 gapPlan27_hi gapPlan27_q2 gapPlan27_hi_q2 gapPlan27_wit2 gapPlan27_allow2 rfl rfl f seed (by change 5421717≤f.WF; omega) (by change f.WF≤5422751; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_split (Or.inl rfl) gapPlan28 gapPlan28_hi gapPlan28_q1 gapPlan28_hi_q1 gapPlan28_wit1 gapPlan28_allow1 rfl rfl f seed (by change 5422752≤f.WF; omega) (by change f.WF≤5423657; omega) ncap S P Az deg onF many complete bad forced gap
            · exact labels_of_split (Or.inr rfl) gapPlan28 gapPlan28_hi gapPlan28_q2 gapPlan28_hi_q2 gapPlan28_wit2 gapPlan28_allow2 rfl rfl f seed (by change 5422752≤f.WF; omega) (by change f.WF≤5423657; omega) ncap S P Az deg onF many complete bad forced gap
        ·
          by_cases h_5424845 : f.WF ≤ 5424845
          ·
            rcases hq with rfl|rfl
            · by_cases hSlice_5424251 : f.WF ≤ 5424251
              · exact labels_of_split (Or.inl rfl) gapPlan29_part0 gapPlan29_part0_hi gapPlan29_part0_q1 gapPlan29_part0_hi_q1 gapPlan29_part0_wit1 gapPlan29_part0_allow1 rfl rfl f seed (by change 5423658≤f.WF; omega) (by change f.WF≤5424251; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inl rfl) gapPlan29_part1 gapPlan29_part1_hi gapPlan29_part1_q1 gapPlan29_part1_hi_q1 gapPlan29_part1_wit1 gapPlan29_part1_allow1 rfl rfl f seed (by change 5424252≤f.WF; omega) (by change f.WF≤5424845; omega) ncap S P Az deg onF many complete bad forced gap
            · by_cases hSlice_5424251 : f.WF ≤ 5424251
              · exact labels_of_split (Or.inr rfl) gapPlan29_part0 gapPlan29_part0_hi gapPlan29_part0_q2 gapPlan29_part0_hi_q2 gapPlan29_part0_wit2 gapPlan29_part0_allow2 rfl rfl f seed (by change 5423658≤f.WF; omega) (by change f.WF≤5424251; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan29_part1 gapPlan29_part1_hi gapPlan29_part1_q2 gapPlan29_part1_hi_q2 gapPlan29_part1_wit2 gapPlan29_part1_allow2 rfl rfl f seed (by change 5424252≤f.WF; omega) (by change f.WF≤5424845; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            rcases hq with rfl|rfl
            · by_cases hSlice_5425489 : f.WF ≤ 5425489
              · exact labels_of_split (Or.inl rfl) gapPlan30_part0 gapPlan30_part0_hi gapPlan30_part0_q1 gapPlan30_part0_hi_q1 gapPlan30_part0_wit1 gapPlan30_part0_allow1 rfl rfl f seed (by change 5424846≤f.WF; omega) (by change f.WF≤5425489; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inl rfl) gapPlan30_part1 gapPlan30_part1_hi gapPlan30_part1_q1 gapPlan30_part1_hi_q1 gapPlan30_part1_wit1 gapPlan30_part1_allow1 rfl rfl f seed (by change 5425490≤f.WF; omega) (by change f.WF≤5426133; omega) ncap S P Az deg onF many complete bad forced gap
            · by_cases hSlice_5425489 : f.WF ≤ 5425489
              · exact labels_of_split (Or.inr rfl) gapPlan30_part0 gapPlan30_part0_hi gapPlan30_part0_q2 gapPlan30_part0_hi_q2 gapPlan30_part0_wit2 gapPlan30_part0_allow2 rfl rfl f seed (by change 5424846≤f.WF; omega) (by change f.WF≤5425489; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan30_part1 gapPlan30_part1_hi gapPlan30_part1_q2 gapPlan30_part1_hi_q2 gapPlan30_part1_wit2 gapPlan30_part1_allow2 rfl rfl f seed (by change 5425490≤f.WF; omega) (by change f.WF≤5426133; omega) ncap S P Az deg onF many complete bad forced gap
      ·
        by_cases h_5427824 : f.WF ≤ 5427824
        ·
          by_cases h_5427099 : f.WF ≤ 5427099
          ·
            rcases hq with rfl|rfl
            · by_cases hSlice_5426616 : f.WF ≤ 5426616
              · exact labels_of_split (Or.inl rfl) gapPlan31_part0 gapPlan31_part0_hi gapPlan31_part0_q1 gapPlan31_part0_hi_q1 gapPlan31_part0_wit1 gapPlan31_part0_allow1 rfl rfl f seed (by change 5426134≤f.WF; omega) (by change f.WF≤5426616; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inl rfl) gapPlan31_part1 gapPlan31_part1_hi gapPlan31_part1_q1 gapPlan31_part1_hi_q1 gapPlan31_part1_wit1 gapPlan31_part1_allow1 rfl rfl f seed (by change 5426617≤f.WF; omega) (by change f.WF≤5427099; omega) ncap S P Az deg onF many complete bad forced gap
            · by_cases hSlice_5426616 : f.WF ≤ 5426616
              · exact labels_of_split (Or.inr rfl) gapPlan31_part0 gapPlan31_part0_hi gapPlan31_part0_q2 gapPlan31_part0_hi_q2 gapPlan31_part0_wit2 gapPlan31_part0_allow2 rfl rfl f seed (by change 5426134≤f.WF; omega) (by change f.WF≤5426616; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan31_part1 gapPlan31_part1_hi gapPlan31_part1_q2 gapPlan31_part1_hi_q2 gapPlan31_part1_wit2 gapPlan31_part1_allow2 rfl rfl f seed (by change 5426617≤f.WF; omega) (by change f.WF≤5427099; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            rcases hq with rfl|rfl
            · by_cases hSlice_5427462 : f.WF ≤ 5427462
              · exact labels_of_split (Or.inl rfl) gapPlan32_part0 gapPlan32_part0_hi gapPlan32_part0_q1 gapPlan32_part0_hi_q1 gapPlan32_part0_wit1 gapPlan32_part0_allow1 rfl rfl f seed (by change 5427100≤f.WF; omega) (by change f.WF≤5427462; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inl rfl) gapPlan32_part1 gapPlan32_part1_hi gapPlan32_part1_q1 gapPlan32_part1_hi_q1 gapPlan32_part1_wit1 gapPlan32_part1_allow1 rfl rfl f seed (by change 5427463≤f.WF; omega) (by change f.WF≤5427824; omega) ncap S P Az deg onF many complete bad forced gap
            · by_cases hSlice_5427462 : f.WF ≤ 5427462
              · exact labels_of_split (Or.inr rfl) gapPlan32_part0 gapPlan32_part0_hi gapPlan32_part0_q2 gapPlan32_part0_hi_q2 gapPlan32_part0_wit2 gapPlan32_part0_allow2 rfl rfl f seed (by change 5427100≤f.WF; omega) (by change f.WF≤5427462; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan32_part1 gapPlan32_part1_hi gapPlan32_part1_q2 gapPlan32_part1_hi_q2 gapPlan32_part1_wit2 gapPlan32_part1_allow2 rfl rfl f seed (by change 5427463≤f.WF; omega) (by change f.WF≤5427824; omega) ncap S P Az deg onF many complete bad forced gap
        ·
          by_cases h_5428640 : f.WF ≤ 5428640
          ·
            rcases hq with rfl|rfl
            · by_cases hSlice_5428232 : f.WF ≤ 5428232
              · exact labels_of_split (Or.inl rfl) gapPlan33_part0 gapPlan33_part0_hi gapPlan33_part0_q1 gapPlan33_part0_hi_q1 gapPlan33_part0_wit1 gapPlan33_part0_allow1 rfl rfl f seed (by change 5427825≤f.WF; omega) (by change f.WF≤5428232; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inl rfl) gapPlan33_part1 gapPlan33_part1_hi gapPlan33_part1_q1 gapPlan33_part1_hi_q1 gapPlan33_part1_wit1 gapPlan33_part1_allow1 rfl rfl f seed (by change 5428233≤f.WF; omega) (by change f.WF≤5428640; omega) ncap S P Az deg onF many complete bad forced gap
            · by_cases hSlice_5428232 : f.WF ≤ 5428232
              · exact labels_of_split (Or.inr rfl) gapPlan33_part0 gapPlan33_part0_hi gapPlan33_part0_q2 gapPlan33_part0_hi_q2 gapPlan33_part0_wit2 gapPlan33_part0_allow2 rfl rfl f seed (by change 5427825≤f.WF; omega) (by change f.WF≤5428232; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan33_part1 gapPlan33_part1_hi gapPlan33_part1_q2 gapPlan33_part1_hi_q2 gapPlan33_part1_wit2 gapPlan33_part1_allow2 rfl rfl f seed (by change 5428233≤f.WF; omega) (by change f.WF≤5428640; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            by_cases h_5429320 : f.WF ≤ 5429320
            ·
              rcases hq with rfl|rfl
              · by_cases hSlice_5428980 : f.WF ≤ 5428980
                · exact labels_of_split (Or.inl rfl) gapPlan34_part0 gapPlan34_part0_hi gapPlan34_part0_q1 gapPlan34_part0_hi_q1 gapPlan34_part0_wit1 gapPlan34_part0_allow1 rfl rfl f seed (by change 5428641≤f.WF; omega) (by change f.WF≤5428980; omega) ncap S P Az deg onF many complete bad forced gap
                · exact labels_of_split (Or.inl rfl) gapPlan34_part1 gapPlan34_part1_hi gapPlan34_part1_q1 gapPlan34_part1_hi_q1 gapPlan34_part1_wit1 gapPlan34_part1_allow1 rfl rfl f seed (by change 5428981≤f.WF; omega) (by change f.WF≤5429320; omega) ncap S P Az deg onF many complete bad forced gap
              · by_cases hSlice_5428980 : f.WF ≤ 5428980
                · exact labels_of_split (Or.inr rfl) gapPlan34_part0 gapPlan34_part0_hi gapPlan34_part0_q2 gapPlan34_part0_hi_q2 gapPlan34_part0_wit2 gapPlan34_part0_allow2 rfl rfl f seed (by change 5428641≤f.WF; omega) (by change f.WF≤5428980; omega) ncap S P Az deg onF many complete bad forced gap
                · exact labels_of_split (Or.inr rfl) gapPlan34_part1 gapPlan34_part1_hi gapPlan34_part1_q2 gapPlan34_part1_hi_q2 gapPlan34_part1_wit2 gapPlan34_part1_allow2 rfl rfl f seed (by change 5428981≤f.WF; omega) (by change f.WF≤5429320; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · by_cases hSlice_5429660 : f.WF ≤ 5429660
                · exact labels_of_split (Or.inl rfl) gapPlan35_part0 gapPlan35_part0_hi gapPlan35_part0_q1 gapPlan35_part0_hi_q1 gapPlan35_part0_wit1 gapPlan35_part0_allow1 rfl rfl f seed (by change 5429321≤f.WF; omega) (by change f.WF≤5429660; omega) ncap S P Az deg onF many complete bad forced gap
                · exact labels_of_split (Or.inl rfl) gapPlan35_part1 gapPlan35_part1_hi gapPlan35_part1_q1 gapPlan35_part1_hi_q1 gapPlan35_part1_wit1 gapPlan35_part1_allow1 rfl rfl f seed (by change 5429661≤f.WF; omega) (by change f.WF≤5430000; omega) ncap S P Az deg onF many complete bad forced gap
              · by_cases hSlice_5429660 : f.WF ≤ 5429660
                · exact labels_of_split (Or.inr rfl) gapPlan35_part0 gapPlan35_part0_hi gapPlan35_part0_q2 gapPlan35_part0_hi_q2 gapPlan35_part0_wit2 gapPlan35_part0_allow2 rfl rfl f seed (by change 5429321≤f.WF; omega) (by change f.WF≤5429660; omega) ncap S P Az deg onF many complete bad forced gap
                · exact labels_of_split (Or.inr rfl) gapPlan35_part1 gapPlan35_part1_hi gapPlan35_part1_q2 gapPlan35_part1_hi_q2 gapPlan35_part1_wit2 gapPlan35_part1_allow2 rfl rfl f seed (by change 5429661≤f.WF; omega) (by change f.WF≤5430000; omega) ncap S P Az deg onF many complete bad forced gap

theorem band1OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5430000)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 19839)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481707 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases h_5402455 : f.WF ≤ 5402455
  ·
    by_cases h_5353465 : f.WF ≤ 5353465
    ·
      by_cases h_5304313 : f.WF ≤ 5304313
      ·
        by_cases h_5275641 : f.WF ≤ 5275641
        ·
          by_cases h_5259257 : f.WF ≤ 5259257
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan0 _ _ gapPlan0_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S Az deg onF many agree forced gap).trans gapPlan0_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan1 _ _ gapPlan1_q1 (by decide) f lift seed (by change 5259258≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S Az deg onF many agree forced gap).trans gapPlan1_deg
        ·
          by_cases h_5292025 : f.WF ≤ 5292025
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan2 _ _ gapPlan2_q1 (by decide) f lift seed (by change 5275642≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S Az deg onF many agree forced gap).trans gapPlan2_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan3 _ _ gapPlan3_q1 (by decide) f lift seed (by change 5292026≤f.WF; omega) (by change f.WF≤5304313; omega) ncap S Az deg onF many agree forced gap).trans gapPlan3_deg
      ·
        by_cases h_5328889 : f.WF ≤ 5328889
        ·
          by_cases h_5316601 : f.WF ≤ 5316601
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan4 _ _ gapPlan4_q1 (by decide) f lift seed (by change 5304314≤f.WF; omega) (by change f.WF≤5316601; omega) ncap S Az deg onF many agree forced gap).trans gapPlan4_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan5 _ _ gapPlan5_q1 (by decide) f lift seed (by change 5316602≤f.WF; omega) (by change f.WF≤5328889; omega) ncap S Az deg onF many agree forced gap).trans gapPlan5_deg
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
      by_cases h_5382137 : f.WF ≤ 5382137
      ·
        by_cases h_5369849 : f.WF ≤ 5369849
        ·
          by_cases h_5361657 : f.WF ≤ 5361657
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan9 _ _ gapPlan9_q1 (by decide) f lift seed (by change 5353466≤f.WF; omega) (by change f.WF≤5361657; omega) ncap S Az deg onF many agree forced gap).trans gapPlan9_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan10 _ _ gapPlan10_q1 (by decide) f lift seed (by change 5361658≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S Az deg onF many agree forced gap).trans gapPlan10_deg
        ·
          by_cases h_5375993 : f.WF ≤ 5375993
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan11 _ _ gapPlan11_q1 (by decide) f lift seed (by change 5369850≤f.WF; omega) (by change f.WF≤5375993; omega) ncap S Az deg onF many agree forced gap).trans gapPlan11_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan12 _ _ gapPlan12_q1 (by decide) f lift seed (by change 5375994≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S Az deg onF many agree forced gap).trans gapPlan12_deg
      ·
        by_cases h_5390329 : f.WF ≤ 5390329
        ·
          by_cases h_5386233 : f.WF ≤ 5386233
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan13 _ _ gapPlan13_q1 (by decide) f lift seed (by change 5382138≤f.WF; omega) (by change f.WF≤5386233; omega) ncap S Az deg onF many agree forced gap).trans gapPlan13_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan14 _ _ gapPlan14_q1 (by decide) f lift seed (by change 5386234≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S Az deg onF many agree forced gap).trans gapPlan14_deg
        ·
          by_cases h_5394425 : f.WF ≤ 5394425
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan15 _ _ gapPlan15_q1 (by decide) f lift seed (by change 5390330≤f.WF; omega) (by change f.WF≤5394425; omega) ncap S Az deg onF many agree forced gap).trans gapPlan15_deg
          ·
            by_cases h_5398521 : f.WF ≤ 5398521
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan16 _ _ gapPlan16_q1 (by decide) f lift seed (by change 5394426≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S Az deg onF many agree forced gap).trans gapPlan16_deg
            ·
              by_cases hSlice_5400488 : f.WF ≤ 5400488
              · exact (B6412ExactScalar.scalar_of_ticket gapPlan17_part0 _ _ gapPlan17_part0_q1 (by decide) f lift seed (by change 5398522≤f.WF; omega) (by change f.WF≤5400488; omega) ncap S Az deg onF many agree forced gap).trans gapPlan17_part0_deg
              · exact (B6412ExactScalar.scalar_of_ticket gapPlan17_part1 _ _ gapPlan17_part1_q1 (by decide) f lift seed (by change 5400489≤f.WF; omega) (by change f.WF≤5402455; omega) ncap S Az deg onF many agree forced gap).trans gapPlan17_part1_deg
  ·
    by_cases h_5421716 : f.WF ≤ 5421716
    ·
      by_cases h_5413852 : f.WF ≤ 5413852
      ·
        by_cases h_5408910 : f.WF ≤ 5408910
        ·
          by_cases h_5405898 : f.WF ≤ 5405898
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan18 _ _ gapPlan18_q1 (by decide) f lift seed (by change 5402456≤f.WF; omega) (by change f.WF≤5405898; omega) ncap S Az deg onF many agree forced gap).trans gapPlan18_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan19 _ _ gapPlan19_q1 (by decide) f lift seed (by change 5405899≤f.WF; omega) (by change f.WF≤5408910; omega) ncap S Az deg onF many agree forced gap).trans gapPlan19_deg
        ·
          by_cases h_5411546 : f.WF ≤ 5411546
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan20 _ _ gapPlan20_q1 (by decide) f lift seed (by change 5408911≤f.WF; omega) (by change f.WF≤5411546; omega) ncap S Az deg onF many agree forced gap).trans gapPlan20_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan21 _ _ gapPlan21_q1 (by decide) f lift seed (by change 5411547≤f.WF; omega) (by change f.WF≤5413852; omega) ncap S Az deg onF many agree forced gap).trans gapPlan21_deg
      ·
        by_cases h_5417636 : f.WF ≤ 5417636
        ·
          by_cases h_5415870 : f.WF ≤ 5415870
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan22 _ _ gapPlan22_q1 (by decide) f lift seed (by change 5413853≤f.WF; omega) (by change f.WF≤5415870; omega) ncap S Az deg onF many agree forced gap).trans gapPlan22_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan23 _ _ gapPlan23_q1 (by decide) f lift seed (by change 5415871≤f.WF; omega) (by change f.WF≤5417636; omega) ncap S Az deg onF many agree forced gap).trans gapPlan23_deg
        ·
          by_cases h_5419181 : f.WF ≤ 5419181
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan24 _ _ gapPlan24_q1 (by decide) f lift seed (by change 5417637≤f.WF; omega) (by change f.WF≤5419181; omega) ncap S Az deg onF many agree forced gap).trans gapPlan24_deg
          ·
            by_cases h_5420533 : f.WF ≤ 5420533
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan25 _ _ gapPlan25_q1 (by decide) f lift seed (by change 5419182≤f.WF; omega) (by change f.WF≤5420533; omega) ncap S Az deg onF many agree forced gap).trans gapPlan25_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan26 _ _ gapPlan26_q1 (by decide) f lift seed (by change 5420534≤f.WF; omega) (by change f.WF≤5421716; omega) ncap S Az deg onF many agree forced gap).trans gapPlan26_deg
    ·
      by_cases h_5426133 : f.WF ≤ 5426133
      ·
        by_cases h_5423657 : f.WF ≤ 5423657
        ·
          by_cases h_5422751 : f.WF ≤ 5422751
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan27 _ _ gapPlan27_q1 (by decide) f lift seed (by change 5421717≤f.WF; omega) (by change f.WF≤5422751; omega) ncap S Az deg onF many agree forced gap).trans gapPlan27_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan28 _ _ gapPlan28_q1 (by decide) f lift seed (by change 5422752≤f.WF; omega) (by change f.WF≤5423657; omega) ncap S Az deg onF many agree forced gap).trans gapPlan28_deg
        ·
          by_cases h_5424845 : f.WF ≤ 5424845
          ·
            by_cases hSlice_5424251 : f.WF ≤ 5424251
            · exact (B6412ExactScalar.scalar_of_ticket gapPlan29_part0 _ _ gapPlan29_part0_q1 (by decide) f lift seed (by change 5423658≤f.WF; omega) (by change f.WF≤5424251; omega) ncap S Az deg onF many agree forced gap).trans gapPlan29_part0_deg
            · exact (B6412ExactScalar.scalar_of_ticket gapPlan29_part1 _ _ gapPlan29_part1_q1 (by decide) f lift seed (by change 5424252≤f.WF; omega) (by change f.WF≤5424845; omega) ncap S Az deg onF many agree forced gap).trans gapPlan29_part1_deg
          ·
            by_cases hSlice_5425489 : f.WF ≤ 5425489
            · exact (B6412ExactScalar.scalar_of_ticket gapPlan30_part0 _ _ gapPlan30_part0_q1 (by decide) f lift seed (by change 5424846≤f.WF; omega) (by change f.WF≤5425489; omega) ncap S Az deg onF many agree forced gap).trans gapPlan30_part0_deg
            · exact (B6412ExactScalar.scalar_of_ticket gapPlan30_part1 _ _ gapPlan30_part1_q1 (by decide) f lift seed (by change 5425490≤f.WF; omega) (by change f.WF≤5426133; omega) ncap S Az deg onF many agree forced gap).trans gapPlan30_part1_deg
      ·
        by_cases h_5427824 : f.WF ≤ 5427824
        ·
          by_cases h_5427099 : f.WF ≤ 5427099
          ·
            by_cases hSlice_5426616 : f.WF ≤ 5426616
            · exact (B6412ExactScalar.scalar_of_ticket gapPlan31_part0 _ _ gapPlan31_part0_q1 (by decide) f lift seed (by change 5426134≤f.WF; omega) (by change f.WF≤5426616; omega) ncap S Az deg onF many agree forced gap).trans gapPlan31_part0_deg
            · exact (B6412ExactScalar.scalar_of_ticket gapPlan31_part1 _ _ gapPlan31_part1_q1 (by decide) f lift seed (by change 5426617≤f.WF; omega) (by change f.WF≤5427099; omega) ncap S Az deg onF many agree forced gap).trans gapPlan31_part1_deg
          ·
            by_cases hSlice_5427462 : f.WF ≤ 5427462
            · exact (B6412ExactScalar.scalar_of_ticket gapPlan32_part0 _ _ gapPlan32_part0_q1 (by decide) f lift seed (by change 5427100≤f.WF; omega) (by change f.WF≤5427462; omega) ncap S Az deg onF many agree forced gap).trans gapPlan32_part0_deg
            · exact (B6412ExactScalar.scalar_of_ticket gapPlan32_part1 _ _ gapPlan32_part1_q1 (by decide) f lift seed (by change 5427463≤f.WF; omega) (by change f.WF≤5427824; omega) ncap S Az deg onF many agree forced gap).trans gapPlan32_part1_deg
        ·
          by_cases h_5428640 : f.WF ≤ 5428640
          ·
            by_cases hSlice_5428232 : f.WF ≤ 5428232
            · exact (B6412ExactScalar.scalar_of_ticket gapPlan33_part0 _ _ gapPlan33_part0_q1 (by decide) f lift seed (by change 5427825≤f.WF; omega) (by change f.WF≤5428232; omega) ncap S Az deg onF many agree forced gap).trans gapPlan33_part0_deg
            · exact (B6412ExactScalar.scalar_of_ticket gapPlan33_part1 _ _ gapPlan33_part1_q1 (by decide) f lift seed (by change 5428233≤f.WF; omega) (by change f.WF≤5428640; omega) ncap S Az deg onF many agree forced gap).trans gapPlan33_part1_deg
          ·
            by_cases h_5429320 : f.WF ≤ 5429320
            ·
              by_cases hSlice_5428980 : f.WF ≤ 5428980
              · exact (B6412ExactScalar.scalar_of_ticket gapPlan34_part0 _ _ gapPlan34_part0_q1 (by decide) f lift seed (by change 5428641≤f.WF; omega) (by change f.WF≤5428980; omega) ncap S Az deg onF many agree forced gap).trans gapPlan34_part0_deg
              · exact (B6412ExactScalar.scalar_of_ticket gapPlan34_part1 _ _ gapPlan34_part1_q1 (by decide) f lift seed (by change 5428981≤f.WF; omega) (by change f.WF≤5429320; omega) ncap S Az deg onF many agree forced gap).trans gapPlan34_part1_deg
            ·
              by_cases hSlice_5429660 : f.WF ≤ 5429660
              · exact (B6412ExactScalar.scalar_of_ticket gapPlan35_part0 _ _ gapPlan35_part0_q1 (by decide) f lift seed (by change 5429321≤f.WF; omega) (by change f.WF≤5429660; omega) ncap S Az deg onF many agree forced gap).trans gapPlan35_part0_deg
              · exact (B6412ExactScalar.scalar_of_ticket gapPlan35_part1 _ _ gapPlan35_part1_q1 (by decide) f lift seed (by change 5429661≤f.WF; omega) (by change f.WF≤5430000; omega) ncap S Az deg onF many agree forced gap).trans gapPlan35_part1_deg

theorem band2OriginalLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5872020)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤19839)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481707≤(Az z).card)
    (complete : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,31000≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤199999000000000000*q := by
  have agree (z : K) (hz : z∈S) (i : I) (hi : i∈Az z) := (complete z hz i).mp hi
  by_cases h_5499897 : f.WF ≤ 5499897
  ·
    by_cases h_5427193 : f.WF ≤ 5427193
    ·
      by_cases h_5357561 : f.WF ≤ 5357561
      ·
        by_cases h_5292025 : f.WF ≤ 5292025
        ·
          by_cases h_5259257 : f.WF ≤ 5259257
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan36 199999000000000000 _ _ gapPlan36_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan36 399998000000000000 _ _ gapPlan36_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5275641 : f.WF ≤ 5275641
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan37 199999000000000000 _ _ gapPlan37_q1 f seed (by change 5259258≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan37 399998000000000000 _ _ gapPlan37_q2 f seed (by change 5259258≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan38 199999000000000000 _ _ gapPlan38_q1 f seed (by change 5275642≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan38 399998000000000000 _ _ gapPlan38_q2 f seed (by change 5275642≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5324793 : f.WF ≤ 5324793
          ·
            by_cases h_5308409 : f.WF ≤ 5308409
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan39 199999000000000000 _ _ gapPlan39_q1 f seed (by change 5292026≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan39 399998000000000000 _ _ gapPlan39_q2 f seed (by change 5292026≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan40 199999000000000000 _ _ gapPlan40_q1 f seed (by change 5308410≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan40 399998000000000000 _ _ gapPlan40_q2 f seed (by change 5308410≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5341177 : f.WF ≤ 5341177
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan41 199999000000000000 _ _ gapPlan41_q1 f seed (by change 5324794≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan41 399998000000000000 _ _ gapPlan41_q2 f seed (by change 5324794≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan42 199999000000000000 _ _ gapPlan42_q1 f seed (by change 5341178≤f.WF; omega) (by change f.WF≤5357561; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan42 399998000000000000 _ _ gapPlan42_q2 f seed (by change 5341178≤f.WF; omega) (by change f.WF≤5357561; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5394425 : f.WF ≤ 5394425
        ·
          by_cases h_5369849 : f.WF ≤ 5369849
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan43 199999000000000000 _ _ gapPlan43_q1 f seed (by change 5357562≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan43 399998000000000000 _ _ gapPlan43_q2 f seed (by change 5357562≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5382137 : f.WF ≤ 5382137
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan44 199999000000000000 _ _ gapPlan44_q1 f seed (by change 5369850≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan44 399998000000000000 _ _ gapPlan44_q2 f seed (by change 5369850≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan45 199999000000000000 _ _ gapPlan45_q1 f seed (by change 5382138≤f.WF; omega) (by change f.WF≤5394425; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan45 399998000000000000 _ _ gapPlan45_q2 f seed (by change 5382138≤f.WF; omega) (by change f.WF≤5394425; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5410809 : f.WF ≤ 5410809
          ·
            by_cases h_5402617 : f.WF ≤ 5402617
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan46 199999000000000000 _ _ gapPlan46_q1 f seed (by change 5394426≤f.WF; omega) (by change f.WF≤5402617; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan46 399998000000000000 _ _ gapPlan46_q2 f seed (by change 5394426≤f.WF; omega) (by change f.WF≤5402617; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan47 199999000000000000 _ _ gapPlan47_q1 f seed (by change 5402618≤f.WF; omega) (by change f.WF≤5410809; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan47 399998000000000000 _ _ gapPlan47_q2 f seed (by change 5402618≤f.WF; omega) (by change f.WF≤5410809; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5419001 : f.WF ≤ 5419001
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan48 199999000000000000 _ _ gapPlan48_q1 f seed (by change 5410810≤f.WF; omega) (by change f.WF≤5419001; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan48 399998000000000000 _ _ gapPlan48_q2 f seed (by change 5410810≤f.WF; omega) (by change f.WF≤5419001; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan49 199999000000000000 _ _ gapPlan49_q1 f seed (by change 5419002≤f.WF; omega) (by change f.WF≤5427193; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan49 399998000000000000 _ _ gapPlan49_q2 f seed (by change 5419002≤f.WF; omega) (by change f.WF≤5427193; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5474297 : f.WF ≤ 5474297
      ·
        by_cases h_5451769 : f.WF ≤ 5451769
        ·
          by_cases h_5435385 : f.WF ≤ 5435385
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan50 199999000000000000 _ _ gapPlan50_q1 f seed (by change 5427194≤f.WF; omega) (by change f.WF≤5435385; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan50 399998000000000000 _ _ gapPlan50_q2 f seed (by change 5427194≤f.WF; omega) (by change f.WF≤5435385; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5443577 : f.WF ≤ 5443577
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan51 199999000000000000 _ _ gapPlan51_q1 f seed (by change 5435386≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan51 399998000000000000 _ _ gapPlan51_q2 f seed (by change 5435386≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan52 gapPlan52_hi gapPlan52_q1 gapPlan52_hi_q1 gapPlan52_wit1 gapPlan52_allow1 rfl rfl f seed (by change 5443578≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan52 gapPlan52_hi gapPlan52_q2 gapPlan52_hi_q2 gapPlan52_wit2 gapPlan52_allow2 rfl rfl f seed (by change 5443578≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many complete bad forced gap
        ·
          by_cases h_5464057 : f.WF ≤ 5464057
          ·
            by_cases h_5457913 : f.WF ≤ 5457913
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan53 199999000000000000 _ _ gapPlan53_q1 f seed (by change 5451770≤f.WF; omega) (by change f.WF≤5457913; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan53 399998000000000000 _ _ gapPlan53_q2 f seed (by change 5451770≤f.WF; omega) (by change f.WF≤5457913; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan54 199999000000000000 _ _ gapPlan54_q1 f seed (by change 5457914≤f.WF; omega) (by change f.WF≤5464057; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan54 399998000000000000 _ _ gapPlan54_q2 f seed (by change 5457914≤f.WF; omega) (by change f.WF≤5464057; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5470201 : f.WF ≤ 5470201
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan55 gapPlan55_hi gapPlan55_q1 gapPlan55_hi_q1 gapPlan55_wit1 gapPlan55_allow1 rfl rfl f seed (by change 5464058≤f.WF; omega) (by change f.WF≤5470201; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan55 gapPlan55_hi gapPlan55_q2 gapPlan55_hi_q2 gapPlan55_wit2 gapPlan55_allow2 rfl rfl f seed (by change 5464058≤f.WF; omega) (by change f.WF≤5470201; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan56 199999000000000000 _ _ gapPlan56_q1 f seed (by change 5470202≤f.WF; omega) (by change f.WF≤5474297; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan56 399998000000000000 _ _ gapPlan56_q2 f seed (by change 5470202≤f.WF; omega) (by change f.WF≤5474297; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5486585 : f.WF ≤ 5486585
        ·
          by_cases h_5478393 : f.WF ≤ 5478393
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan57 199999000000000000 _ _ gapPlan57_q1 f seed (by change 5474298≤f.WF; omega) (by change f.WF≤5478393; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan57 399998000000000000 _ _ gapPlan57_q2 f seed (by change 5474298≤f.WF; omega) (by change f.WF≤5478393; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5482489 : f.WF ≤ 5482489
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan58 199999000000000000 _ _ gapPlan58_q1 f seed (by change 5478394≤f.WF; omega) (by change f.WF≤5482489; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan58 399998000000000000 _ _ gapPlan58_q2 f seed (by change 5478394≤f.WF; omega) (by change f.WF≤5482489; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan59 gapPlan59_hi gapPlan59_q1 gapPlan59_hi_q1 gapPlan59_wit1 gapPlan59_allow1 rfl rfl f seed (by change 5482490≤f.WF; omega) (by change f.WF≤5486585; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan59 gapPlan59_hi gapPlan59_q2 gapPlan59_hi_q2 gapPlan59_wit2 gapPlan59_allow2 rfl rfl f seed (by change 5482490≤f.WF; omega) (by change f.WF≤5486585; omega) ncap S P Az deg onF many complete bad forced gap
        ·
          by_cases h_5493753 : f.WF ≤ 5493753
          ·
            by_cases h_5490681 : f.WF ≤ 5490681
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan60 gapPlan60_hi gapPlan60_q1 gapPlan60_hi_q1 gapPlan60_wit1 gapPlan60_allow1 rfl rfl f seed (by change 5486586≤f.WF; omega) (by change f.WF≤5490681; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan60 gapPlan60_hi gapPlan60_q2 gapPlan60_hi_q2 gapPlan60_wit2 gapPlan60_allow2 rfl rfl f seed (by change 5486586≤f.WF; omega) (by change f.WF≤5490681; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan61 gapPlan61_hi gapPlan61_q1 gapPlan61_hi_q1 gapPlan61_wit1 gapPlan61_allow1 rfl rfl f seed (by change 5490682≤f.WF; omega) (by change f.WF≤5493753; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan61 gapPlan61_hi gapPlan61_q2 gapPlan61_hi_q2 gapPlan61_wit2 gapPlan61_allow2 rfl rfl f seed (by change 5490682≤f.WF; omega) (by change f.WF≤5493753; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            by_cases h_5496825 : f.WF ≤ 5496825
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan62 gapPlan62_hi gapPlan62_q1 gapPlan62_hi_q1 gapPlan62_wit1 gapPlan62_allow1 rfl rfl f seed (by change 5493754≤f.WF; omega) (by change f.WF≤5496825; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan62 gapPlan62_hi gapPlan62_q2 gapPlan62_hi_q2 gapPlan62_wit2 gapPlan62_allow2 rfl rfl f seed (by change 5493754≤f.WF; omega) (by change f.WF≤5496825; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan63 gapPlan63_hi gapPlan63_q1 gapPlan63_hi_q1 gapPlan63_wit1 gapPlan63_allow1 rfl rfl f seed (by change 5496826≤f.WF; omega) (by change f.WF≤5499897; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan63 gapPlan63_hi gapPlan63_q2 gapPlan63_hi_q2 gapPlan63_wit2 gapPlan63_allow2 rfl rfl f seed (by change 5496826≤f.WF; omega) (by change f.WF≤5499897; omega) ncap S P Az deg onF many complete bad forced gap
  ·
    by_cases h_5522937 : f.WF ≤ 5522937
    ·
      by_cases h_5514233 : f.WF ≤ 5514233
      ·
        by_cases h_5506041 : f.WF ≤ 5506041
        ·
          by_cases h_5501945 : f.WF ≤ 5501945
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan64 199999000000000000 _ _ gapPlan64_q1 f seed (by change 5499898≤f.WF; omega) (by change f.WF≤5501945; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan64 399998000000000000 _ _ gapPlan64_q2 f seed (by change 5499898≤f.WF; omega) (by change f.WF≤5501945; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5503993 : f.WF ≤ 5503993
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan65 gapPlan65_hi gapPlan65_q1 gapPlan65_hi_q1 gapPlan65_wit1 gapPlan65_allow1 rfl rfl f seed (by change 5501946≤f.WF; omega) (by change f.WF≤5503993; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan65 gapPlan65_hi gapPlan65_q2 gapPlan65_hi_q2 gapPlan65_wit2 gapPlan65_allow2 rfl rfl f seed (by change 5501946≤f.WF; omega) (by change f.WF≤5503993; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan66 gapPlan66_hi gapPlan66_q1 gapPlan66_hi_q1 gapPlan66_wit1 gapPlan66_allow1 rfl rfl f seed (by change 5503994≤f.WF; omega) (by change f.WF≤5506041; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan66 gapPlan66_hi gapPlan66_q2 gapPlan66_hi_q2 gapPlan66_wit2 gapPlan66_allow2 rfl rfl f seed (by change 5503994≤f.WF; omega) (by change f.WF≤5506041; omega) ncap S P Az deg onF many complete bad forced gap
        ·
          by_cases h_5510137 : f.WF ≤ 5510137
          ·
            by_cases h_5508089 : f.WF ≤ 5508089
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan67 gapPlan67_hi gapPlan67_q1 gapPlan67_hi_q1 gapPlan67_wit1 gapPlan67_allow1 rfl rfl f seed (by change 5506042≤f.WF; omega) (by change f.WF≤5508089; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan67 gapPlan67_hi gapPlan67_q2 gapPlan67_hi_q2 gapPlan67_wit2 gapPlan67_allow2 rfl rfl f seed (by change 5506042≤f.WF; omega) (by change f.WF≤5508089; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan68 gapPlan68_hi gapPlan68_q1 gapPlan68_hi_q1 gapPlan68_wit1 gapPlan68_allow1 rfl rfl f seed (by change 5508090≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan68 gapPlan68_hi gapPlan68_q2 gapPlan68_hi_q2 gapPlan68_wit2 gapPlan68_allow2 rfl rfl f seed (by change 5508090≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            by_cases h_5512185 : f.WF ≤ 5512185
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan69 gapPlan69_hi gapPlan69_q1 gapPlan69_hi_q1 gapPlan69_wit1 gapPlan69_allow1 rfl rfl f seed (by change 5510138≤f.WF; omega) (by change f.WF≤5512185; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan69 gapPlan69_hi gapPlan69_q2 gapPlan69_hi_q2 gapPlan69_wit2 gapPlan69_allow2 rfl rfl f seed (by change 5510138≤f.WF; omega) (by change f.WF≤5512185; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · by_cases hSlice_5513209 : f.WF ≤ 5513209
                · exact labels_of_split (Or.inl rfl) gapPlan70_part0 gapPlan70_part0_hi gapPlan70_part0_q1 gapPlan70_part0_hi_q1 gapPlan70_part0_wit1 gapPlan70_part0_allow1 rfl rfl f seed (by change 5512186≤f.WF; omega) (by change f.WF≤5513209; omega) ncap S P Az deg onF many complete bad forced gap
                · exact labels_of_split (Or.inl rfl) gapPlan70_part1 gapPlan70_part1_hi gapPlan70_part1_q1 gapPlan70_part1_hi_q1 gapPlan70_part1_wit1 gapPlan70_part1_allow1 rfl rfl f seed (by change 5513210≤f.WF; omega) (by change f.WF≤5514233; omega) ncap S P Az deg onF many complete bad forced gap
              · by_cases hSlice_5513209 : f.WF ≤ 5513209
                · exact labels_of_split (Or.inr rfl) gapPlan70_part0 gapPlan70_part0_hi gapPlan70_part0_q2 gapPlan70_part0_hi_q2 gapPlan70_part0_wit2 gapPlan70_part0_allow2 rfl rfl f seed (by change 5512186≤f.WF; omega) (by change f.WF≤5513209; omega) ncap S P Az deg onF many complete bad forced gap
                · exact labels_of_split (Or.inr rfl) gapPlan70_part1 gapPlan70_part1_hi gapPlan70_part1_q2 gapPlan70_part1_hi_q2 gapPlan70_part1_wit2 gapPlan70_part1_allow2 rfl rfl f seed (by change 5513210≤f.WF; omega) (by change f.WF≤5514233; omega) ncap S P Az deg onF many complete bad forced gap
      ·
        by_cases h_5518841 : f.WF ≤ 5518841
        ·
          by_cases h_5515769 : f.WF ≤ 5515769
          ·
            rcases hq with rfl|rfl
            · exact labels_of_split (Or.inl rfl) gapPlan71 gapPlan71_hi gapPlan71_q1 gapPlan71_hi_q1 gapPlan71_wit1 gapPlan71_allow1 rfl rfl f seed (by change 5514234≤f.WF; omega) (by change f.WF≤5515769; omega) ncap S P Az deg onF many complete bad forced gap
            · exact labels_of_split (Or.inr rfl) gapPlan71 gapPlan71_hi gapPlan71_q2 gapPlan71_hi_q2 gapPlan71_wit2 gapPlan71_allow2 rfl rfl f seed (by change 5514234≤f.WF; omega) (by change f.WF≤5515769; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            by_cases h_5517305 : f.WF ≤ 5517305
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan72 gapPlan72_hi gapPlan72_q1 gapPlan72_hi_q1 gapPlan72_wit1 gapPlan72_allow1 rfl rfl f seed (by change 5515770≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan72 gapPlan72_hi gapPlan72_q2 gapPlan72_hi_q2 gapPlan72_wit2 gapPlan72_allow2 rfl rfl f seed (by change 5515770≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan73 gapPlan73_hi gapPlan73_q1 gapPlan73_hi_q1 gapPlan73_wit1 gapPlan73_allow1 rfl rfl f seed (by change 5517306≤f.WF; omega) (by change f.WF≤5518841; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan73 gapPlan73_hi gapPlan73_q2 gapPlan73_hi_q2 gapPlan73_wit2 gapPlan73_allow2 rfl rfl f seed (by change 5517306≤f.WF; omega) (by change f.WF≤5518841; omega) ncap S P Az deg onF many complete bad forced gap
        ·
          by_cases h_5520889 : f.WF ≤ 5520889
          ·
            by_cases h_5519865 : f.WF ≤ 5519865
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan74 gapPlan74_hi gapPlan74_q1 gapPlan74_hi_q1 gapPlan74_wit1 gapPlan74_allow1 rfl rfl f seed (by change 5518842≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan74 gapPlan74_hi gapPlan74_q2 gapPlan74_hi_q2 gapPlan74_wit2 gapPlan74_allow2 rfl rfl f seed (by change 5518842≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan75 gapPlan75_hi gapPlan75_q1 gapPlan75_hi_q1 gapPlan75_wit1 gapPlan75_allow1 rfl rfl f seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520889; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan75 gapPlan75_hi gapPlan75_q2 gapPlan75_hi_q2 gapPlan75_wit2 gapPlan75_allow2 rfl rfl f seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520889; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            by_cases h_5521913 : f.WF ≤ 5521913
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan76 gapPlan76_hi gapPlan76_q1 gapPlan76_hi_q1 gapPlan76_wit1 gapPlan76_allow1 rfl rfl f seed (by change 5520890≤f.WF; omega) (by change f.WF≤5521913; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan76 gapPlan76_hi gapPlan76_q2 gapPlan76_hi_q2 gapPlan76_wit2 gapPlan76_allow2 rfl rfl f seed (by change 5520890≤f.WF; omega) (by change f.WF≤5521913; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan77 gapPlan77_hi gapPlan77_q1 gapPlan77_hi_q1 gapPlan77_wit1 gapPlan77_allow1 rfl rfl f seed (by change 5521914≤f.WF; omega) (by change f.WF≤5522937; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan77 gapPlan77_hi gapPlan77_q2 gapPlan77_hi_q2 gapPlan77_wit2 gapPlan77_allow2 rfl rfl f seed (by change 5521914≤f.WF; omega) (by change f.WF≤5522937; omega) ncap S P Az deg onF many complete bad forced gap
    ·
      by_cases h_5536761 : f.WF ≤ 5536761
      ·
        by_cases h_5526009 : f.WF ≤ 5526009
        ·
          by_cases h_5523961 : f.WF ≤ 5523961
          ·
            rcases hq with rfl|rfl
            · exact labels_of_split (Or.inl rfl) gapPlan78 gapPlan78_hi gapPlan78_q1 gapPlan78_hi_q1 gapPlan78_wit1 gapPlan78_allow1 rfl rfl f seed (by change 5522938≤f.WF; omega) (by change f.WF≤5523961; omega) ncap S P Az deg onF many complete bad forced gap
            · exact labels_of_split (Or.inr rfl) gapPlan78 gapPlan78_hi gapPlan78_q2 gapPlan78_hi_q2 gapPlan78_wit2 gapPlan78_allow2 rfl rfl f seed (by change 5522938≤f.WF; omega) (by change f.WF≤5523961; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            by_cases h_5524985 : f.WF ≤ 5524985
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan79 gapPlan79_hi gapPlan79_q1 gapPlan79_hi_q1 gapPlan79_wit1 gapPlan79_allow1 rfl rfl f seed (by change 5523962≤f.WF; omega) (by change f.WF≤5524985; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan79 gapPlan79_hi gapPlan79_q2 gapPlan79_hi_q2 gapPlan79_wit2 gapPlan79_allow2 rfl rfl f seed (by change 5523962≤f.WF; omega) (by change f.WF≤5524985; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan80 gapPlan80_hi gapPlan80_q1 gapPlan80_hi_q1 gapPlan80_wit1 gapPlan80_allow1 rfl rfl f seed (by change 5524986≤f.WF; omega) (by change f.WF≤5526009; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan80 gapPlan80_hi gapPlan80_q2 gapPlan80_hi_q2 gapPlan80_wit2 gapPlan80_allow2 rfl rfl f seed (by change 5524986≤f.WF; omega) (by change f.WF≤5526009; omega) ncap S P Az deg onF many complete bad forced gap
        ·
          by_cases h_5529593 : f.WF ≤ 5529593
          ·
            by_cases h_5527545 : f.WF ≤ 5527545
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan81 gapPlan81_hi gapPlan81_q1 gapPlan81_hi_q1 gapPlan81_wit1 gapPlan81_allow1 rfl rfl f seed (by change 5526010≤f.WF; omega) (by change f.WF≤5527545; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan81 gapPlan81_hi gapPlan81_q2 gapPlan81_hi_q2 gapPlan81_wit2 gapPlan81_allow2 rfl rfl f seed (by change 5526010≤f.WF; omega) (by change f.WF≤5527545; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan82 gapPlan82_hi gapPlan82_q1 gapPlan82_hi_q1 gapPlan82_wit1 gapPlan82_allow1 rfl rfl f seed (by change 5527546≤f.WF; omega) (by change f.WF≤5529593; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan82 gapPlan82_hi gapPlan82_q2 gapPlan82_hi_q2 gapPlan82_wit2 gapPlan82_allow2 rfl rfl f seed (by change 5527546≤f.WF; omega) (by change f.WF≤5529593; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            by_cases h_5532665 : f.WF ≤ 5532665
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan83 gapPlan83_hi gapPlan83_q1 gapPlan83_hi_q1 gapPlan83_wit1 gapPlan83_allow1 rfl rfl f seed (by change 5529594≤f.WF; omega) (by change f.WF≤5532665; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan83 gapPlan83_hi gapPlan83_q2 gapPlan83_hi_q2 gapPlan83_wit2 gapPlan83_allow2 rfl rfl f seed (by change 5529594≤f.WF; omega) (by change f.WF≤5532665; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan84 gapPlan84_hi gapPlan84_q1 gapPlan84_hi_q1 gapPlan84_wit1 gapPlan84_allow1 rfl rfl f seed (by change 5532666≤f.WF; omega) (by change f.WF≤5536761; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan84 gapPlan84_hi gapPlan84_q2 gapPlan84_hi_q2 gapPlan84_wit2 gapPlan84_allow2 rfl rfl f seed (by change 5532666≤f.WF; omega) (by change f.WF≤5536761; omega) ncap S P Az deg onF many complete bad forced gap
      ·
        by_cases h_5616633 : f.WF ≤ 5616633
        ·
          by_cases h_5542905 : f.WF ≤ 5542905
          ·
            rcases hq with rfl|rfl
            · exact labels_of_split (Or.inl rfl) gapPlan85 gapPlan85_hi gapPlan85_q1 gapPlan85_hi_q1 gapPlan85_wit1 gapPlan85_allow1 rfl rfl f seed (by change 5536762≤f.WF; omega) (by change f.WF≤5542905; omega) ncap S P Az deg onF many complete bad forced gap
            · exact labels_of_split (Or.inr rfl) gapPlan85 gapPlan85_hi gapPlan85_q2 gapPlan85_hi_q2 gapPlan85_wit2 gapPlan85_allow2 rfl rfl f seed (by change 5536762≤f.WF; omega) (by change f.WF≤5542905; omega) ncap S P Az deg onF many complete bad forced gap
          ·
            by_cases h_5551097 : f.WF ≤ 5551097
            ·
              rcases hq with rfl|rfl
              · exact labels_of_split (Or.inl rfl) gapPlan86 gapPlan86_hi gapPlan86_q1 gapPlan86_hi_q1 gapPlan86_wit1 gapPlan86_allow1 rfl rfl f seed (by change 5542906≤f.WF; omega) (by change f.WF≤5551097; omega) ncap S P Az deg onF many complete bad forced gap
              · exact labels_of_split (Or.inr rfl) gapPlan86 gapPlan86_hi gapPlan86_q2 gapPlan86_hi_q2 gapPlan86_wit2 gapPlan86_allow2 rfl rfl f seed (by change 5542906≤f.WF; omega) (by change f.WF≤5551097; omega) ncap S P Az deg onF many complete bad forced gap
            ·
              rcases hq with rfl|rfl
              · by_cases hSlice_5567481 : f.WF ≤ 5567481
                · by_cases hSlice_5559289 : f.WF ≤ 5559289
                  · exact labels_of_ticket (Or.inl rfl) gapPlan87_part0 199999000000000000 _ _ gapPlan87_part0_q1 f seed (by change 5551098≤f.WF; omega) (by change f.WF≤5559289; omega) ncap S P Az deg onF many agree bad forced gap
                  · exact labels_of_ticket (Or.inl rfl) gapPlan87_part1 199999000000000000 _ _ gapPlan87_part1_q1 f seed (by change 5559290≤f.WF; omega) (by change f.WF≤5567481; omega) ncap S P Az deg onF many agree bad forced gap
                · by_cases hSlice_5583865 : f.WF ≤ 5583865
                  · exact labels_of_ticket (Or.inl rfl) gapPlan87_part2 199999000000000000 _ _ gapPlan87_part2_q1 f seed (by change 5567482≤f.WF; omega) (by change f.WF≤5583865; omega) ncap S P Az deg onF many agree bad forced gap
                  · exact labels_of_ticket (Or.inl rfl) gapPlan87_part3 199999000000000000 _ _ gapPlan87_part3_q1 f seed (by change 5583866≤f.WF; omega) (by change f.WF≤5616633; omega) ncap S P Az deg onF many agree bad forced gap
              · by_cases hSlice_5567481 : f.WF ≤ 5567481
                · by_cases hSlice_5559289 : f.WF ≤ 5559289
                  · exact labels_of_ticket (Or.inr rfl) gapPlan87_part0 399998000000000000 _ _ gapPlan87_part0_q2 f seed (by change 5551098≤f.WF; omega) (by change f.WF≤5559289; omega) ncap S P Az deg onF many agree bad forced gap
                  · exact labels_of_ticket (Or.inr rfl) gapPlan87_part1 399998000000000000 _ _ gapPlan87_part1_q2 f seed (by change 5559290≤f.WF; omega) (by change f.WF≤5567481; omega) ncap S P Az deg onF many agree bad forced gap
                · by_cases hSlice_5583865 : f.WF ≤ 5583865
                  · exact labels_of_ticket (Or.inr rfl) gapPlan87_part2 399998000000000000 _ _ gapPlan87_part2_q2 f seed (by change 5567482≤f.WF; omega) (by change f.WF≤5583865; omega) ncap S P Az deg onF many agree bad forced gap
                  · exact labels_of_ticket (Or.inr rfl) gapPlan87_part3 399998000000000000 _ _ gapPlan87_part3_q2 f seed (by change 5583866≤f.WF; omega) (by change f.WF≤5616633; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5747705 : f.WF ≤ 5747705
          ·
            by_cases h_5682169 : f.WF ≤ 5682169
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan88 199999000000000000 _ _ gapPlan88_q1 f seed (by change 5616634≤f.WF; omega) (by change f.WF≤5682169; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan88 399998000000000000 _ _ gapPlan88_q2 f seed (by change 5616634≤f.WF; omega) (by change f.WF≤5682169; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan89 199999000000000000 _ _ gapPlan89_q1 f seed (by change 5682170≤f.WF; omega) (by change f.WF≤5747705; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan89 399998000000000000 _ _ gapPlan89_q2 f seed (by change 5682170≤f.WF; omega) (by change f.WF≤5747705; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5813241 : f.WF ≤ 5813241
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan90 199999000000000000 _ _ gapPlan90_q1 f seed (by change 5747706≤f.WF; omega) (by change f.WF≤5813241; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan90 399998000000000000 _ _ gapPlan90_q2 f seed (by change 5747706≤f.WF; omega) (by change f.WF≤5813241; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan91 199999000000000000 _ _ gapPlan91_q1 f seed (by change 5813242≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan91 399998000000000000 _ _ gapPlan91_q2 f seed (by change 5813242≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap

theorem band2OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 19839)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481707 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 31000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases h_5499897 : f.WF ≤ 5499897
  ·
    by_cases h_5427193 : f.WF ≤ 5427193
    ·
      by_cases h_5357561 : f.WF ≤ 5357561
      ·
        by_cases h_5292025 : f.WF ≤ 5292025
        ·
          by_cases h_5259257 : f.WF ≤ 5259257
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan36 _ _ gapPlan36_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S Az deg onF many agree forced gap).trans gapPlan36_deg
          ·
            by_cases h_5275641 : f.WF ≤ 5275641
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan37 _ _ gapPlan37_q1 (by decide) f lift seed (by change 5259258≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S Az deg onF many agree forced gap).trans gapPlan37_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan38 _ _ gapPlan38_q1 (by decide) f lift seed (by change 5275642≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S Az deg onF many agree forced gap).trans gapPlan38_deg
        ·
          by_cases h_5324793 : f.WF ≤ 5324793
          ·
            by_cases h_5308409 : f.WF ≤ 5308409
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan39 _ _ gapPlan39_q1 (by decide) f lift seed (by change 5292026≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S Az deg onF many agree forced gap).trans gapPlan39_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan40 _ _ gapPlan40_q1 (by decide) f lift seed (by change 5308410≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S Az deg onF many agree forced gap).trans gapPlan40_deg
          ·
            by_cases h_5341177 : f.WF ≤ 5341177
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan41 _ _ gapPlan41_q1 (by decide) f lift seed (by change 5324794≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S Az deg onF many agree forced gap).trans gapPlan41_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan42 _ _ gapPlan42_q1 (by decide) f lift seed (by change 5341178≤f.WF; omega) (by change f.WF≤5357561; omega) ncap S Az deg onF many agree forced gap).trans gapPlan42_deg
      ·
        by_cases h_5394425 : f.WF ≤ 5394425
        ·
          by_cases h_5369849 : f.WF ≤ 5369849
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan43 _ _ gapPlan43_q1 (by decide) f lift seed (by change 5357562≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S Az deg onF many agree forced gap).trans gapPlan43_deg
          ·
            by_cases h_5382137 : f.WF ≤ 5382137
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan44 _ _ gapPlan44_q1 (by decide) f lift seed (by change 5369850≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S Az deg onF many agree forced gap).trans gapPlan44_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan45 _ _ gapPlan45_q1 (by decide) f lift seed (by change 5382138≤f.WF; omega) (by change f.WF≤5394425; omega) ncap S Az deg onF many agree forced gap).trans gapPlan45_deg
        ·
          by_cases h_5410809 : f.WF ≤ 5410809
          ·
            by_cases h_5402617 : f.WF ≤ 5402617
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan46 _ _ gapPlan46_q1 (by decide) f lift seed (by change 5394426≤f.WF; omega) (by change f.WF≤5402617; omega) ncap S Az deg onF many agree forced gap).trans gapPlan46_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan47 _ _ gapPlan47_q1 (by decide) f lift seed (by change 5402618≤f.WF; omega) (by change f.WF≤5410809; omega) ncap S Az deg onF many agree forced gap).trans gapPlan47_deg
          ·
            by_cases h_5419001 : f.WF ≤ 5419001
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan48 _ _ gapPlan48_q1 (by decide) f lift seed (by change 5410810≤f.WF; omega) (by change f.WF≤5419001; omega) ncap S Az deg onF many agree forced gap).trans gapPlan48_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan49 _ _ gapPlan49_q1 (by decide) f lift seed (by change 5419002≤f.WF; omega) (by change f.WF≤5427193; omega) ncap S Az deg onF many agree forced gap).trans gapPlan49_deg
    ·
      by_cases h_5474297 : f.WF ≤ 5474297
      ·
        by_cases h_5451769 : f.WF ≤ 5451769
        ·
          by_cases h_5435385 : f.WF ≤ 5435385
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan50 _ _ gapPlan50_q1 (by decide) f lift seed (by change 5427194≤f.WF; omega) (by change f.WF≤5435385; omega) ncap S Az deg onF many agree forced gap).trans gapPlan50_deg
          ·
            by_cases h_5443577 : f.WF ≤ 5443577
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan51 _ _ gapPlan51_q1 (by decide) f lift seed (by change 5435386≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S Az deg onF many agree forced gap).trans gapPlan51_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan52 _ _ gapPlan52_q1 (by decide) f lift seed (by change 5443578≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S Az deg onF many agree forced gap).trans gapPlan52_deg
        ·
          by_cases h_5464057 : f.WF ≤ 5464057
          ·
            by_cases h_5457913 : f.WF ≤ 5457913
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan53 _ _ gapPlan53_q1 (by decide) f lift seed (by change 5451770≤f.WF; omega) (by change f.WF≤5457913; omega) ncap S Az deg onF many agree forced gap).trans gapPlan53_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan54 _ _ gapPlan54_q1 (by decide) f lift seed (by change 5457914≤f.WF; omega) (by change f.WF≤5464057; omega) ncap S Az deg onF many agree forced gap).trans gapPlan54_deg
          ·
            by_cases h_5470201 : f.WF ≤ 5470201
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan55 _ _ gapPlan55_q1 (by decide) f lift seed (by change 5464058≤f.WF; omega) (by change f.WF≤5470201; omega) ncap S Az deg onF many agree forced gap).trans gapPlan55_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan56 _ _ gapPlan56_q1 (by decide) f lift seed (by change 5470202≤f.WF; omega) (by change f.WF≤5474297; omega) ncap S Az deg onF many agree forced gap).trans gapPlan56_deg
      ·
        by_cases h_5486585 : f.WF ≤ 5486585
        ·
          by_cases h_5478393 : f.WF ≤ 5478393
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan57 _ _ gapPlan57_q1 (by decide) f lift seed (by change 5474298≤f.WF; omega) (by change f.WF≤5478393; omega) ncap S Az deg onF many agree forced gap).trans gapPlan57_deg
          ·
            by_cases h_5482489 : f.WF ≤ 5482489
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan58 _ _ gapPlan58_q1 (by decide) f lift seed (by change 5478394≤f.WF; omega) (by change f.WF≤5482489; omega) ncap S Az deg onF many agree forced gap).trans gapPlan58_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan59 _ _ gapPlan59_q1 (by decide) f lift seed (by change 5482490≤f.WF; omega) (by change f.WF≤5486585; omega) ncap S Az deg onF many agree forced gap).trans gapPlan59_deg
        ·
          by_cases h_5493753 : f.WF ≤ 5493753
          ·
            by_cases h_5490681 : f.WF ≤ 5490681
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan60 _ _ gapPlan60_q1 (by decide) f lift seed (by change 5486586≤f.WF; omega) (by change f.WF≤5490681; omega) ncap S Az deg onF many agree forced gap).trans gapPlan60_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan61 _ _ gapPlan61_q1 (by decide) f lift seed (by change 5490682≤f.WF; omega) (by change f.WF≤5493753; omega) ncap S Az deg onF many agree forced gap).trans gapPlan61_deg
          ·
            by_cases h_5496825 : f.WF ≤ 5496825
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan62 _ _ gapPlan62_q1 (by decide) f lift seed (by change 5493754≤f.WF; omega) (by change f.WF≤5496825; omega) ncap S Az deg onF many agree forced gap).trans gapPlan62_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan63 _ _ gapPlan63_q1 (by decide) f lift seed (by change 5496826≤f.WF; omega) (by change f.WF≤5499897; omega) ncap S Az deg onF many agree forced gap).trans gapPlan63_deg
  ·
    by_cases h_5522937 : f.WF ≤ 5522937
    ·
      by_cases h_5514233 : f.WF ≤ 5514233
      ·
        by_cases h_5506041 : f.WF ≤ 5506041
        ·
          by_cases h_5501945 : f.WF ≤ 5501945
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan64 _ _ gapPlan64_q1 (by decide) f lift seed (by change 5499898≤f.WF; omega) (by change f.WF≤5501945; omega) ncap S Az deg onF many agree forced gap).trans gapPlan64_deg
          ·
            by_cases h_5503993 : f.WF ≤ 5503993
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan65 _ _ gapPlan65_q1 (by decide) f lift seed (by change 5501946≤f.WF; omega) (by change f.WF≤5503993; omega) ncap S Az deg onF many agree forced gap).trans gapPlan65_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan66 _ _ gapPlan66_q1 (by decide) f lift seed (by change 5503994≤f.WF; omega) (by change f.WF≤5506041; omega) ncap S Az deg onF many agree forced gap).trans gapPlan66_deg
        ·
          by_cases h_5510137 : f.WF ≤ 5510137
          ·
            by_cases h_5508089 : f.WF ≤ 5508089
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan67 _ _ gapPlan67_q1 (by decide) f lift seed (by change 5506042≤f.WF; omega) (by change f.WF≤5508089; omega) ncap S Az deg onF many agree forced gap).trans gapPlan67_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan68 _ _ gapPlan68_q1 (by decide) f lift seed (by change 5508090≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S Az deg onF many agree forced gap).trans gapPlan68_deg
          ·
            by_cases h_5512185 : f.WF ≤ 5512185
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan69 _ _ gapPlan69_q1 (by decide) f lift seed (by change 5510138≤f.WF; omega) (by change f.WF≤5512185; omega) ncap S Az deg onF many agree forced gap).trans gapPlan69_deg
            ·
              by_cases hSlice_5513209 : f.WF ≤ 5513209
              · exact (B6412ExactScalar.scalar_of_ticket gapPlan70_part0 _ _ gapPlan70_part0_q1 (by decide) f lift seed (by change 5512186≤f.WF; omega) (by change f.WF≤5513209; omega) ncap S Az deg onF many agree forced gap).trans gapPlan70_part0_deg
              · exact (B6412ExactScalar.scalar_of_ticket gapPlan70_part1 _ _ gapPlan70_part1_q1 (by decide) f lift seed (by change 5513210≤f.WF; omega) (by change f.WF≤5514233; omega) ncap S Az deg onF many agree forced gap).trans gapPlan70_part1_deg
      ·
        by_cases h_5518841 : f.WF ≤ 5518841
        ·
          by_cases h_5515769 : f.WF ≤ 5515769
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan71 _ _ gapPlan71_q1 (by decide) f lift seed (by change 5514234≤f.WF; omega) (by change f.WF≤5515769; omega) ncap S Az deg onF many agree forced gap).trans gapPlan71_deg
          ·
            by_cases h_5517305 : f.WF ≤ 5517305
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan72 _ _ gapPlan72_q1 (by decide) f lift seed (by change 5515770≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S Az deg onF many agree forced gap).trans gapPlan72_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan73 _ _ gapPlan73_q1 (by decide) f lift seed (by change 5517306≤f.WF; omega) (by change f.WF≤5518841; omega) ncap S Az deg onF many agree forced gap).trans gapPlan73_deg
        ·
          by_cases h_5520889 : f.WF ≤ 5520889
          ·
            by_cases h_5519865 : f.WF ≤ 5519865
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan74 _ _ gapPlan74_q1 (by decide) f lift seed (by change 5518842≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S Az deg onF many agree forced gap).trans gapPlan74_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan75 _ _ gapPlan75_q1 (by decide) f lift seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520889; omega) ncap S Az deg onF many agree forced gap).trans gapPlan75_deg
          ·
            by_cases h_5521913 : f.WF ≤ 5521913
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan76 _ _ gapPlan76_q1 (by decide) f lift seed (by change 5520890≤f.WF; omega) (by change f.WF≤5521913; omega) ncap S Az deg onF many agree forced gap).trans gapPlan76_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan77 _ _ gapPlan77_q1 (by decide) f lift seed (by change 5521914≤f.WF; omega) (by change f.WF≤5522937; omega) ncap S Az deg onF many agree forced gap).trans gapPlan77_deg
    ·
      by_cases h_5536761 : f.WF ≤ 5536761
      ·
        by_cases h_5526009 : f.WF ≤ 5526009
        ·
          by_cases h_5523961 : f.WF ≤ 5523961
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan78 _ _ gapPlan78_q1 (by decide) f lift seed (by change 5522938≤f.WF; omega) (by change f.WF≤5523961; omega) ncap S Az deg onF many agree forced gap).trans gapPlan78_deg
          ·
            by_cases h_5524985 : f.WF ≤ 5524985
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan79 _ _ gapPlan79_q1 (by decide) f lift seed (by change 5523962≤f.WF; omega) (by change f.WF≤5524985; omega) ncap S Az deg onF many agree forced gap).trans gapPlan79_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan80 _ _ gapPlan80_q1 (by decide) f lift seed (by change 5524986≤f.WF; omega) (by change f.WF≤5526009; omega) ncap S Az deg onF many agree forced gap).trans gapPlan80_deg
        ·
          by_cases h_5529593 : f.WF ≤ 5529593
          ·
            by_cases h_5527545 : f.WF ≤ 5527545
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan81 _ _ gapPlan81_q1 (by decide) f lift seed (by change 5526010≤f.WF; omega) (by change f.WF≤5527545; omega) ncap S Az deg onF many agree forced gap).trans gapPlan81_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan82 _ _ gapPlan82_q1 (by decide) f lift seed (by change 5527546≤f.WF; omega) (by change f.WF≤5529593; omega) ncap S Az deg onF many agree forced gap).trans gapPlan82_deg
          ·
            by_cases h_5532665 : f.WF ≤ 5532665
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan83 _ _ gapPlan83_q1 (by decide) f lift seed (by change 5529594≤f.WF; omega) (by change f.WF≤5532665; omega) ncap S Az deg onF many agree forced gap).trans gapPlan83_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan84 _ _ gapPlan84_q1 (by decide) f lift seed (by change 5532666≤f.WF; omega) (by change f.WF≤5536761; omega) ncap S Az deg onF many agree forced gap).trans gapPlan84_deg
      ·
        by_cases h_5616633 : f.WF ≤ 5616633
        ·
          by_cases h_5542905 : f.WF ≤ 5542905
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan85 _ _ gapPlan85_q1 (by decide) f lift seed (by change 5536762≤f.WF; omega) (by change f.WF≤5542905; omega) ncap S Az deg onF many agree forced gap).trans gapPlan85_deg
          ·
            by_cases h_5551097 : f.WF ≤ 5551097
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan86 _ _ gapPlan86_q1 (by decide) f lift seed (by change 5542906≤f.WF; omega) (by change f.WF≤5551097; omega) ncap S Az deg onF many agree forced gap).trans gapPlan86_deg
            ·
              by_cases hSlice_5567481 : f.WF ≤ 5567481
              · by_cases hSlice_5559289 : f.WF ≤ 5559289
                · exact (B6412ExactScalar.scalar_of_ticket gapPlan87_part0 _ _ gapPlan87_part0_q1 (by decide) f lift seed (by change 5551098≤f.WF; omega) (by change f.WF≤5559289; omega) ncap S Az deg onF many agree forced gap).trans gapPlan87_part0_deg
                · exact (B6412ExactScalar.scalar_of_ticket gapPlan87_part1 _ _ gapPlan87_part1_q1 (by decide) f lift seed (by change 5559290≤f.WF; omega) (by change f.WF≤5567481; omega) ncap S Az deg onF many agree forced gap).trans gapPlan87_part1_deg
              · by_cases hSlice_5583865 : f.WF ≤ 5583865
                · exact (B6412ExactScalar.scalar_of_ticket gapPlan87_part2 _ _ gapPlan87_part2_q1 (by decide) f lift seed (by change 5567482≤f.WF; omega) (by change f.WF≤5583865; omega) ncap S Az deg onF many agree forced gap).trans gapPlan87_part2_deg
                · exact (B6412ExactScalar.scalar_of_ticket gapPlan87_part3 _ _ gapPlan87_part3_q1 (by decide) f lift seed (by change 5583866≤f.WF; omega) (by change f.WF≤5616633; omega) ncap S Az deg onF many agree forced gap).trans gapPlan87_part3_deg
        ·
          by_cases h_5747705 : f.WF ≤ 5747705
          ·
            by_cases h_5682169 : f.WF ≤ 5682169
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan88 _ _ gapPlan88_q1 (by decide) f lift seed (by change 5616634≤f.WF; omega) (by change f.WF≤5682169; omega) ncap S Az deg onF many agree forced gap).trans gapPlan88_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan89 _ _ gapPlan89_q1 (by decide) f lift seed (by change 5682170≤f.WF; omega) (by change f.WF≤5747705; omega) ncap S Az deg onF many agree forced gap).trans gapPlan89_deg
          ·
            by_cases h_5813241 : f.WF ≤ 5813241
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan90 _ _ gapPlan90_q1 (by decide) f lift seed (by change 5747706≤f.WF; omega) (by change f.WF≤5813241; omega) ncap S Az deg onF many agree forced gap).trans gapPlan90_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan91 _ _ gapPlan91_q1 (by decide) f lift seed (by change 5813242≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S Az deg onF many agree forced gap).trans gapPlan91_deg

end ProximityPrize.SubmissionBinaryLower.B6412GapBank
