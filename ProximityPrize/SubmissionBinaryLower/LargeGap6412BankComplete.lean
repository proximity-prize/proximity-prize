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
    (low : 5242874≤f.WF) (high : f.WF≤5422500)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤21119)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤1080000000000000000*q := by
  by_cases h_5403897 : f.WF ≤ 5403897
  ·
    by_cases h_5358284 : f.WF ≤ 5358284
    ·
      by_cases h_5299409 : f.WF ≤ 5299409
      ·
        by_cases h_5264069 : f.WF ≤ 5264069
        ·
          by_cases h_5243119 : f.WF ≤ 5243119
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan0 1080000000000000000 _ _ gapPlan0_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5243119; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan0 2160000000000000000 _ _ gapPlan0_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5243119; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan1 1080000000000000000 _ _ gapPlan1_q1 f seed (by change 5243120≤f.WF; omega) (by change f.WF≤5264069; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan1 2160000000000000000 _ _ gapPlan1_q2 f seed (by change 5243120≤f.WF; omega) (by change f.WF≤5264069; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5282764 : f.WF ≤ 5282764
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan2 1080000000000000000 _ _ gapPlan2_q1 f seed (by change 5264070≤f.WF; omega) (by change f.WF≤5282764; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan2 2160000000000000000 _ _ gapPlan2_q2 f seed (by change 5264070≤f.WF; omega) (by change f.WF≤5282764; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan3 1080000000000000000 _ _ gapPlan3_q1 f seed (by change 5282765≤f.WF; omega) (by change f.WF≤5299409; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan3 2160000000000000000 _ _ gapPlan3_q2 f seed (by change 5282765≤f.WF; omega) (by change f.WF≤5299409; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5327321 : f.WF ≤ 5327321
        ·
          by_cases h_5314203 : f.WF ≤ 5314203
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan4 1080000000000000000 _ _ gapPlan4_q1 f seed (by change 5299410≤f.WF; omega) (by change f.WF≤5314203; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan4 2160000000000000000 _ _ gapPlan4_q2 f seed (by change 5299410≤f.WF; omega) (by change f.WF≤5314203; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan5 1080000000000000000 _ _ gapPlan5_q1 f seed (by change 5314204≤f.WF; omega) (by change f.WF≤5327321; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan5 2160000000000000000 _ _ gapPlan5_q2 f seed (by change 5314204≤f.WF; omega) (by change f.WF≤5327321; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5338941 : f.WF ≤ 5338941
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan6 1080000000000000000 _ _ gapPlan6_q1 f seed (by change 5327322≤f.WF; omega) (by change f.WF≤5338941; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan6 2160000000000000000 _ _ gapPlan6_q2 f seed (by change 5327322≤f.WF; omega) (by change f.WF≤5338941; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5349209 : f.WF ≤ 5349209
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan7 1080000000000000000 _ _ gapPlan7_q1 f seed (by change 5338942≤f.WF; omega) (by change f.WF≤5349209; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan7 2160000000000000000 _ _ gapPlan7_q2 f seed (by change 5338942≤f.WF; omega) (by change f.WF≤5349209; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan8 1080000000000000000 _ _ gapPlan8_q1 f seed (by change 5349210≤f.WF; omega) (by change f.WF≤5358284; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan8 2160000000000000000 _ _ gapPlan8_q2 f seed (by change 5349210≤f.WF; omega) (by change f.WF≤5358284; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5384995 : f.WF ≤ 5384995
      ·
        by_cases h_5373335 : f.WF ≤ 5373335
        ·
          by_cases h_5366286 : f.WF ≤ 5366286
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan9 1080000000000000000 _ _ gapPlan9_q1 f seed (by change 5358285≤f.WF; omega) (by change f.WF≤5366286; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan9 2160000000000000000 _ _ gapPlan9_q2 f seed (by change 5358285≤f.WF; omega) (by change f.WF≤5366286; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan10 1080000000000000000 _ _ gapPlan10_q1 f seed (by change 5366287≤f.WF; omega) (by change f.WF≤5373335; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan10 2160000000000000000 _ _ gapPlan10_q2 f seed (by change 5366287≤f.WF; omega) (by change f.WF≤5373335; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5379538 : f.WF ≤ 5379538
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan11 1080000000000000000 _ _ gapPlan11_q1 f seed (by change 5373336≤f.WF; omega) (by change f.WF≤5379538; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan11 2160000000000000000 _ _ gapPlan11_q2 f seed (by change 5373336≤f.WF; omega) (by change f.WF≤5379538; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan12 1080000000000000000 _ _ gapPlan12_q1 f seed (by change 5379539≤f.WF; omega) (by change f.WF≤5384995; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan12 2160000000000000000 _ _ gapPlan12_q2 f seed (by change 5379539≤f.WF; omega) (by change f.WF≤5384995; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5394037 : f.WF ≤ 5394037
        ·
          by_cases h_5389816 : f.WF ≤ 5389816
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan13 1080000000000000000 _ _ gapPlan13_q1 f seed (by change 5384996≤f.WF; omega) (by change f.WF≤5389816; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan13 2160000000000000000 _ _ gapPlan13_q2 f seed (by change 5384996≤f.WF; omega) (by change f.WF≤5389816; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan14 1080000000000000000 _ _ gapPlan14_q1 f seed (by change 5389817≤f.WF; omega) (by change f.WF≤5394037; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan14 2160000000000000000 _ _ gapPlan14_q2 f seed (by change 5389817≤f.WF; omega) (by change f.WF≤5394037; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5397756 : f.WF ≤ 5397756
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan15 1080000000000000000 _ _ gapPlan15_q1 f seed (by change 5394038≤f.WF; omega) (by change f.WF≤5397756; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan15 2160000000000000000 _ _ gapPlan15_q2 f seed (by change 5394038≤f.WF; omega) (by change f.WF≤5397756; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5401027 : f.WF ≤ 5401027
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan16 1080000000000000000 _ _ gapPlan16_q1 f seed (by change 5397757≤f.WF; omega) (by change f.WF≤5401027; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan16 2160000000000000000 _ _ gapPlan16_q2 f seed (by change 5397757≤f.WF; omega) (by change f.WF≤5401027; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan17 1080000000000000000 _ _ gapPlan17_q1 f seed (by change 5401028≤f.WF; omega) (by change f.WF≤5403897; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan17 2160000000000000000 _ _ gapPlan17_q2 f seed (by change 5401028≤f.WF; omega) (by change f.WF≤5403897; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5418017 : f.WF ≤ 5418017
    ·
      by_cases h_5412234 : f.WF ≤ 5412234
      ·
        by_cases h_5408614 : f.WF ≤ 5408614
        ·
          by_cases h_5406414 : f.WF ≤ 5406414
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan18 1080000000000000000 _ _ gapPlan18_q1 f seed (by change 5403898≤f.WF; omega) (by change f.WF≤5406414; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan18 2160000000000000000 _ _ gapPlan18_q2 f seed (by change 5403898≤f.WF; omega) (by change f.WF≤5406414; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan19 1080000000000000000 _ _ gapPlan19_q1 f seed (by change 5406415≤f.WF; omega) (by change f.WF≤5408614; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan19 2160000000000000000 _ _ gapPlan19_q2 f seed (by change 5406415≤f.WF; omega) (by change f.WF≤5408614; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5410531 : f.WF ≤ 5410531
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan20 1080000000000000000 _ _ gapPlan20_q1 f seed (by change 5408615≤f.WF; omega) (by change f.WF≤5410531; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan20 2160000000000000000 _ _ gapPlan20_q2 f seed (by change 5408615≤f.WF; omega) (by change f.WF≤5410531; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan21 1080000000000000000 _ _ gapPlan21_q1 f seed (by change 5410532≤f.WF; omega) (by change f.WF≤5412234; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan21 2160000000000000000 _ _ gapPlan21_q2 f seed (by change 5410532≤f.WF; omega) (by change f.WF≤5412234; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5415020 : f.WF ≤ 5415020
        ·
          by_cases h_5413709 : f.WF ≤ 5413709
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan22 1080000000000000000 _ _ gapPlan22_q1 f seed (by change 5412235≤f.WF; omega) (by change f.WF≤5413709; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan22 2160000000000000000 _ _ gapPlan22_q2 f seed (by change 5412235≤f.WF; omega) (by change f.WF≤5413709; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan23 1080000000000000000 _ _ gapPlan23_q1 f seed (by change 5413710≤f.WF; omega) (by change f.WF≤5415020; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan23 2160000000000000000 _ _ gapPlan23_q2 f seed (by change 5413710≤f.WF; omega) (by change f.WF≤5415020; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5416145 : f.WF ≤ 5416145
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan24 1080000000000000000 _ _ gapPlan24_q1 f seed (by change 5415021≤f.WF; omega) (by change f.WF≤5416145; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan24 2160000000000000000 _ _ gapPlan24_q2 f seed (by change 5415021≤f.WF; omega) (by change f.WF≤5416145; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5417144 : f.WF ≤ 5417144
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan25 1080000000000000000 _ _ gapPlan25_q1 f seed (by change 5416146≤f.WF; omega) (by change f.WF≤5417144; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan25 2160000000000000000 _ _ gapPlan25_q2 f seed (by change 5416146≤f.WF; omega) (by change f.WF≤5417144; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan26 1080000000000000000 _ _ gapPlan26_q1 f seed (by change 5417145≤f.WF; omega) (by change f.WF≤5418017; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan26 2160000000000000000 _ _ gapPlan26_q2 f seed (by change 5417145≤f.WF; omega) (by change f.WF≤5418017; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5420989 : f.WF ≤ 5420989
      ·
        by_cases h_5419434 : f.WF ≤ 5419434
        ·
          by_cases h_5418767 : f.WF ≤ 5418767
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan27 1080000000000000000 _ _ gapPlan27_q1 f seed (by change 5418018≤f.WF; omega) (by change f.WF≤5418767; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan27 2160000000000000000 _ _ gapPlan27_q2 f seed (by change 5418018≤f.WF; omega) (by change f.WF≤5418767; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan28 1080000000000000000 _ _ gapPlan28_q1 f seed (by change 5418768≤f.WF; omega) (by change f.WF≤5419434; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan28 2160000000000000000 _ _ gapPlan28_q2 f seed (by change 5418768≤f.WF; omega) (by change f.WF≤5419434; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5420026 : f.WF ≤ 5420026
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan29 1080000000000000000 _ _ gapPlan29_q1 f seed (by change 5419435≤f.WF; omega) (by change f.WF≤5420026; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan29 2160000000000000000 _ _ gapPlan29_q2 f seed (by change 5419435≤f.WF; omega) (by change f.WF≤5420026; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5420552 : f.WF ≤ 5420552
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan30 1080000000000000000 _ _ gapPlan30_q1 f seed (by change 5420027≤f.WF; omega) (by change f.WF≤5420552; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan30 2160000000000000000 _ _ gapPlan30_q2 f seed (by change 5420027≤f.WF; omega) (by change f.WF≤5420552; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan31 1080000000000000000 _ _ gapPlan31_q1 f seed (by change 5420553≤f.WF; omega) (by change f.WF≤5420989; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan31 2160000000000000000 _ _ gapPlan31_q2 f seed (by change 5420553≤f.WF; omega) (by change f.WF≤5420989; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5421702 : f.WF ≤ 5421702
        ·
          by_cases h_5421367 : f.WF ≤ 5421367
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan32 1080000000000000000 _ _ gapPlan32_q1 f seed (by change 5420990≤f.WF; omega) (by change f.WF≤5421367; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan32 2160000000000000000 _ _ gapPlan32_q2 f seed (by change 5420990≤f.WF; omega) (by change f.WF≤5421367; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan33 1080000000000000000 _ _ gapPlan33_q1 f seed (by change 5421368≤f.WF; omega) (by change f.WF≤5421702; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan33 2160000000000000000 _ _ gapPlan33_q2 f seed (by change 5421368≤f.WF; omega) (by change f.WF≤5421702; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5422000 : f.WF ≤ 5422000
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan34 1080000000000000000 _ _ gapPlan34_q1 f seed (by change 5421703≤f.WF; omega) (by change f.WF≤5422000; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan34 2160000000000000000 _ _ gapPlan34_q2 f seed (by change 5421703≤f.WF; omega) (by change f.WF≤5422000; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5422265 : f.WF ≤ 5422265
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan35 1080000000000000000 _ _ gapPlan35_q1 f seed (by change 5422001≤f.WF; omega) (by change f.WF≤5422265; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan35 2160000000000000000 _ _ gapPlan35_q2 f seed (by change 5422001≤f.WF; omega) (by change f.WF≤5422265; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan36 1080000000000000000 _ _ gapPlan36_q1 f seed (by change 5422266≤f.WF; omega) (by change f.WF≤5422500; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan36 2160000000000000000 _ _ gapPlan36_q2 f seed (by change 5422266≤f.WF; omega) (by change f.WF≤5422500; omega) ncap S P Az deg onF many agree bad forced gap

theorem band1OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5422500)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 21119)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 8000 := by
  by_cases h_5403897 : f.WF ≤ 5403897
  ·
    by_cases h_5358284 : f.WF ≤ 5358284
    ·
      by_cases h_5299409 : f.WF ≤ 5299409
      ·
        by_cases h_5264069 : f.WF ≤ 5264069
        ·
          by_cases h_5243119 : f.WF ≤ 5243119
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan0 _ _ gapPlan0_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5243119; omega) ncap S Az deg onF many agree forced gap).trans gapPlan0_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan1 _ _ gapPlan1_q1 (by decide) f lift seed (by change 5243120≤f.WF; omega) (by change f.WF≤5264069; omega) ncap S Az deg onF many agree forced gap).trans gapPlan1_deg
        ·
          by_cases h_5282764 : f.WF ≤ 5282764
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan2 _ _ gapPlan2_q1 (by decide) f lift seed (by change 5264070≤f.WF; omega) (by change f.WF≤5282764; omega) ncap S Az deg onF many agree forced gap).trans gapPlan2_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan3 _ _ gapPlan3_q1 (by decide) f lift seed (by change 5282765≤f.WF; omega) (by change f.WF≤5299409; omega) ncap S Az deg onF many agree forced gap).trans gapPlan3_deg
      ·
        by_cases h_5327321 : f.WF ≤ 5327321
        ·
          by_cases h_5314203 : f.WF ≤ 5314203
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan4 _ _ gapPlan4_q1 (by decide) f lift seed (by change 5299410≤f.WF; omega) (by change f.WF≤5314203; omega) ncap S Az deg onF many agree forced gap).trans gapPlan4_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan5 _ _ gapPlan5_q1 (by decide) f lift seed (by change 5314204≤f.WF; omega) (by change f.WF≤5327321; omega) ncap S Az deg onF many agree forced gap).trans gapPlan5_deg
        ·
          by_cases h_5338941 : f.WF ≤ 5338941
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan6 _ _ gapPlan6_q1 (by decide) f lift seed (by change 5327322≤f.WF; omega) (by change f.WF≤5338941; omega) ncap S Az deg onF many agree forced gap).trans gapPlan6_deg
          ·
            by_cases h_5349209 : f.WF ≤ 5349209
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan7 _ _ gapPlan7_q1 (by decide) f lift seed (by change 5338942≤f.WF; omega) (by change f.WF≤5349209; omega) ncap S Az deg onF many agree forced gap).trans gapPlan7_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan8 _ _ gapPlan8_q1 (by decide) f lift seed (by change 5349210≤f.WF; omega) (by change f.WF≤5358284; omega) ncap S Az deg onF many agree forced gap).trans gapPlan8_deg
    ·
      by_cases h_5384995 : f.WF ≤ 5384995
      ·
        by_cases h_5373335 : f.WF ≤ 5373335
        ·
          by_cases h_5366286 : f.WF ≤ 5366286
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan9 _ _ gapPlan9_q1 (by decide) f lift seed (by change 5358285≤f.WF; omega) (by change f.WF≤5366286; omega) ncap S Az deg onF many agree forced gap).trans gapPlan9_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan10 _ _ gapPlan10_q1 (by decide) f lift seed (by change 5366287≤f.WF; omega) (by change f.WF≤5373335; omega) ncap S Az deg onF many agree forced gap).trans gapPlan10_deg
        ·
          by_cases h_5379538 : f.WF ≤ 5379538
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan11 _ _ gapPlan11_q1 (by decide) f lift seed (by change 5373336≤f.WF; omega) (by change f.WF≤5379538; omega) ncap S Az deg onF many agree forced gap).trans gapPlan11_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan12 _ _ gapPlan12_q1 (by decide) f lift seed (by change 5379539≤f.WF; omega) (by change f.WF≤5384995; omega) ncap S Az deg onF many agree forced gap).trans gapPlan12_deg
      ·
        by_cases h_5394037 : f.WF ≤ 5394037
        ·
          by_cases h_5389816 : f.WF ≤ 5389816
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan13 _ _ gapPlan13_q1 (by decide) f lift seed (by change 5384996≤f.WF; omega) (by change f.WF≤5389816; omega) ncap S Az deg onF many agree forced gap).trans gapPlan13_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan14 _ _ gapPlan14_q1 (by decide) f lift seed (by change 5389817≤f.WF; omega) (by change f.WF≤5394037; omega) ncap S Az deg onF many agree forced gap).trans gapPlan14_deg
        ·
          by_cases h_5397756 : f.WF ≤ 5397756
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan15 _ _ gapPlan15_q1 (by decide) f lift seed (by change 5394038≤f.WF; omega) (by change f.WF≤5397756; omega) ncap S Az deg onF many agree forced gap).trans gapPlan15_deg
          ·
            by_cases h_5401027 : f.WF ≤ 5401027
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan16 _ _ gapPlan16_q1 (by decide) f lift seed (by change 5397757≤f.WF; omega) (by change f.WF≤5401027; omega) ncap S Az deg onF many agree forced gap).trans gapPlan16_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan17 _ _ gapPlan17_q1 (by decide) f lift seed (by change 5401028≤f.WF; omega) (by change f.WF≤5403897; omega) ncap S Az deg onF many agree forced gap).trans gapPlan17_deg
  ·
    by_cases h_5418017 : f.WF ≤ 5418017
    ·
      by_cases h_5412234 : f.WF ≤ 5412234
      ·
        by_cases h_5408614 : f.WF ≤ 5408614
        ·
          by_cases h_5406414 : f.WF ≤ 5406414
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan18 _ _ gapPlan18_q1 (by decide) f lift seed (by change 5403898≤f.WF; omega) (by change f.WF≤5406414; omega) ncap S Az deg onF many agree forced gap).trans gapPlan18_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan19 _ _ gapPlan19_q1 (by decide) f lift seed (by change 5406415≤f.WF; omega) (by change f.WF≤5408614; omega) ncap S Az deg onF many agree forced gap).trans gapPlan19_deg
        ·
          by_cases h_5410531 : f.WF ≤ 5410531
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan20 _ _ gapPlan20_q1 (by decide) f lift seed (by change 5408615≤f.WF; omega) (by change f.WF≤5410531; omega) ncap S Az deg onF many agree forced gap).trans gapPlan20_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan21 _ _ gapPlan21_q1 (by decide) f lift seed (by change 5410532≤f.WF; omega) (by change f.WF≤5412234; omega) ncap S Az deg onF many agree forced gap).trans gapPlan21_deg
      ·
        by_cases h_5415020 : f.WF ≤ 5415020
        ·
          by_cases h_5413709 : f.WF ≤ 5413709
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan22 _ _ gapPlan22_q1 (by decide) f lift seed (by change 5412235≤f.WF; omega) (by change f.WF≤5413709; omega) ncap S Az deg onF many agree forced gap).trans gapPlan22_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan23 _ _ gapPlan23_q1 (by decide) f lift seed (by change 5413710≤f.WF; omega) (by change f.WF≤5415020; omega) ncap S Az deg onF many agree forced gap).trans gapPlan23_deg
        ·
          by_cases h_5416145 : f.WF ≤ 5416145
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan24 _ _ gapPlan24_q1 (by decide) f lift seed (by change 5415021≤f.WF; omega) (by change f.WF≤5416145; omega) ncap S Az deg onF many agree forced gap).trans gapPlan24_deg
          ·
            by_cases h_5417144 : f.WF ≤ 5417144
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan25 _ _ gapPlan25_q1 (by decide) f lift seed (by change 5416146≤f.WF; omega) (by change f.WF≤5417144; omega) ncap S Az deg onF many agree forced gap).trans gapPlan25_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan26 _ _ gapPlan26_q1 (by decide) f lift seed (by change 5417145≤f.WF; omega) (by change f.WF≤5418017; omega) ncap S Az deg onF many agree forced gap).trans gapPlan26_deg
    ·
      by_cases h_5420989 : f.WF ≤ 5420989
      ·
        by_cases h_5419434 : f.WF ≤ 5419434
        ·
          by_cases h_5418767 : f.WF ≤ 5418767
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan27 _ _ gapPlan27_q1 (by decide) f lift seed (by change 5418018≤f.WF; omega) (by change f.WF≤5418767; omega) ncap S Az deg onF many agree forced gap).trans gapPlan27_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan28 _ _ gapPlan28_q1 (by decide) f lift seed (by change 5418768≤f.WF; omega) (by change f.WF≤5419434; omega) ncap S Az deg onF many agree forced gap).trans gapPlan28_deg
        ·
          by_cases h_5420026 : f.WF ≤ 5420026
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan29 _ _ gapPlan29_q1 (by decide) f lift seed (by change 5419435≤f.WF; omega) (by change f.WF≤5420026; omega) ncap S Az deg onF many agree forced gap).trans gapPlan29_deg
          ·
            by_cases h_5420552 : f.WF ≤ 5420552
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan30 _ _ gapPlan30_q1 (by decide) f lift seed (by change 5420027≤f.WF; omega) (by change f.WF≤5420552; omega) ncap S Az deg onF many agree forced gap).trans gapPlan30_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan31 _ _ gapPlan31_q1 (by decide) f lift seed (by change 5420553≤f.WF; omega) (by change f.WF≤5420989; omega) ncap S Az deg onF many agree forced gap).trans gapPlan31_deg
      ·
        by_cases h_5421702 : f.WF ≤ 5421702
        ·
          by_cases h_5421367 : f.WF ≤ 5421367
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan32 _ _ gapPlan32_q1 (by decide) f lift seed (by change 5420990≤f.WF; omega) (by change f.WF≤5421367; omega) ncap S Az deg onF many agree forced gap).trans gapPlan32_deg
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan33 _ _ gapPlan33_q1 (by decide) f lift seed (by change 5421368≤f.WF; omega) (by change f.WF≤5421702; omega) ncap S Az deg onF many agree forced gap).trans gapPlan33_deg
        ·
          by_cases h_5422000 : f.WF ≤ 5422000
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan34 _ _ gapPlan34_q1 (by decide) f lift seed (by change 5421703≤f.WF; omega) (by change f.WF≤5422000; omega) ncap S Az deg onF many agree forced gap).trans gapPlan34_deg
          ·
            by_cases h_5422265 : f.WF ≤ 5422265
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan35 _ _ gapPlan35_q1 (by decide) f lift seed (by change 5422001≤f.WF; omega) (by change f.WF≤5422265; omega) ncap S Az deg onF many agree forced gap).trans gapPlan35_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan36 _ _ gapPlan36_q1 (by decide) f lift seed (by change 5422266≤f.WF; omega) (by change f.WF≤5422500; omega) ncap S Az deg onF many agree forced gap).trans gapPlan36_deg

theorem band2OriginalLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5872020)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤21119)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,32500≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤540000000000000000*q := by
  by_cases h_5511776 : f.WF ≤ 5511776
  ·
    by_cases h_5459431 : f.WF ≤ 5459431
    ·
      by_cases h_5387115 : f.WF ≤ 5387115
      ·
        by_cases h_5310931 : f.WF ≤ 5310931
        ·
          by_cases h_5256514 : f.WF ≤ 5256514
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan37 540000000000000000 _ _ gapPlan37_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5256514; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan37 1080000000000000000 _ _ gapPlan37_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5256514; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5285310 : f.WF ≤ 5285310
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan38 540000000000000000 _ _ gapPlan38_q1 f seed (by change 5256515≤f.WF; omega) (by change f.WF≤5285310; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan38 1080000000000000000 _ _ gapPlan38_q2 f seed (by change 5256515≤f.WF; omega) (by change f.WF≤5285310; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan39 540000000000000000 _ _ gapPlan39_q1 f seed (by change 5285311≤f.WF; omega) (by change f.WF≤5310931; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan39 1080000000000000000 _ _ gapPlan39_q2 f seed (by change 5285311≤f.WF; omega) (by change f.WF≤5310931; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5353765 : f.WF ≤ 5353765
          ·
            by_cases h_5333658 : f.WF ≤ 5333658
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan40 540000000000000000 _ _ gapPlan40_q1 f seed (by change 5310932≤f.WF; omega) (by change f.WF≤5333658; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan40 1080000000000000000 _ _ gapPlan40_q2 f seed (by change 5310932≤f.WF; omega) (by change f.WF≤5333658; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan41 540000000000000000 _ _ gapPlan41_q1 f seed (by change 5333659≤f.WF; omega) (by change f.WF≤5353765; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan41 1080000000000000000 _ _ gapPlan41_q2 f seed (by change 5333659≤f.WF; omega) (by change f.WF≤5353765; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5371492 : f.WF ≤ 5371492
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan42 540000000000000000 _ _ gapPlan42_q1 f seed (by change 5353766≤f.WF; omega) (by change f.WF≤5371492; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan42 1080000000000000000 _ _ gapPlan42_q2 f seed (by change 5353766≤f.WF; omega) (by change f.WF≤5371492; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan43 540000000000000000 _ _ gapPlan43_q1 f seed (by change 5371493≤f.WF; omega) (by change f.WF≤5387115; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan43 1080000000000000000 _ _ gapPlan43_q2 f seed (by change 5371493≤f.WF; omega) (by change f.WF≤5387115; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5424371 : f.WF ≤ 5424371
        ·
          by_cases h_5400843 : f.WF ≤ 5400843
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan44 540000000000000000 _ _ gapPlan44_q1 f seed (by change 5387116≤f.WF; omega) (by change f.WF≤5400843; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan44 1080000000000000000 _ _ gapPlan44_q2 f seed (by change 5387116≤f.WF; omega) (by change f.WF≤5400843; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5413180 : f.WF ≤ 5413180
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan45 540000000000000000 _ _ gapPlan45_q1 f seed (by change 5400844≤f.WF; omega) (by change f.WF≤5413180; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan45 1080000000000000000 _ _ gapPlan45_q2 f seed (by change 5400844≤f.WF; omega) (by change f.WF≤5413180; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan46 540000000000000000 _ _ gapPlan46_q1 f seed (by change 5413181≤f.WF; omega) (by change f.WF≤5424371; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan46 1080000000000000000 _ _ gapPlan46_q2 f seed (by change 5413181≤f.WF; omega) (by change f.WF≤5424371; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5443651 : f.WF ≤ 5443651
          ·
            by_cases h_5434502 : f.WF ≤ 5434502
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan47 540000000000000000 _ _ gapPlan47_q1 f seed (by change 5424372≤f.WF; omega) (by change f.WF≤5434502; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan47 1080000000000000000 _ _ gapPlan47_q2 f seed (by change 5424372≤f.WF; omega) (by change f.WF≤5434502; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan48 540000000000000000 _ _ gapPlan48_q1 f seed (by change 5434503≤f.WF; omega) (by change f.WF≤5443651; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan48 1080000000000000000 _ _ gapPlan48_q2 f seed (by change 5434503≤f.WF; omega) (by change f.WF≤5443651; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5451938 : f.WF ≤ 5451938
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan49 540000000000000000 _ _ gapPlan49_q1 f seed (by change 5443652≤f.WF; omega) (by change f.WF≤5451938; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan49 1080000000000000000 _ _ gapPlan49_q2 f seed (by change 5443652≤f.WF; omega) (by change f.WF≤5451938; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan50 540000000000000000 _ _ gapPlan50_q1 f seed (by change 5451939≤f.WF; omega) (by change f.WF≤5459431; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan50 1080000000000000000 _ _ gapPlan50_q2 f seed (by change 5451939≤f.WF; omega) (by change f.WF≤5459431; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5494813 : f.WF ≤ 5494813
      ·
        by_cases h_5477752 : f.WF ≤ 5477752
        ·
          by_cases h_5466193 : f.WF ≤ 5466193
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan51 540000000000000000 _ _ gapPlan51_q1 f seed (by change 5459432≤f.WF; omega) (by change f.WF≤5466193; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan51 1080000000000000000 _ _ gapPlan51_q2 f seed (by change 5459432≤f.WF; omega) (by change f.WF≤5466193; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5472280 : f.WF ≤ 5472280
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan52 540000000000000000 _ _ gapPlan52_q1 f seed (by change 5466194≤f.WF; omega) (by change f.WF≤5472280; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan52 1080000000000000000 _ _ gapPlan52_q2 f seed (by change 5466194≤f.WF; omega) (by change f.WF≤5472280; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan53 540000000000000000 _ _ gapPlan53_q1 f seed (by change 5472281≤f.WF; omega) (by change f.WF≤5477752; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan53 1080000000000000000 _ _ gapPlan53_q2 f seed (by change 5472281≤f.WF; omega) (by change f.WF≤5477752; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5487171 : f.WF ≤ 5487171
          ·
            by_cases h_5482699 : f.WF ≤ 5482699
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan54 540000000000000000 _ _ gapPlan54_q1 f seed (by change 5477753≤f.WF; omega) (by change f.WF≤5482699; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan54 1080000000000000000 _ _ gapPlan54_q2 f seed (by change 5477753≤f.WF; omega) (by change f.WF≤5482699; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan55 540000000000000000 _ _ gapPlan55_q1 f seed (by change 5482700≤f.WF; omega) (by change f.WF≤5487171; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan55 1080000000000000000 _ _ gapPlan55_q2 f seed (by change 5482700≤f.WF; omega) (by change f.WF≤5487171; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5491196 : f.WF ≤ 5491196
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan56 540000000000000000 _ _ gapPlan56_q1 f seed (by change 5487172≤f.WF; omega) (by change f.WF≤5491196; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan56 1080000000000000000 _ _ gapPlan56_q2 f seed (by change 5487172≤f.WF; omega) (by change f.WF≤5491196; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan57 540000000000000000 _ _ gapPlan57_q1 f seed (by change 5491197≤f.WF; omega) (by change f.WF≤5494813; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan57 1080000000000000000 _ _ gapPlan57_q2 f seed (by change 5491197≤f.WF; omega) (by change f.WF≤5494813; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5503636 : f.WF ≤ 5503636
        ·
          by_cases h_5498080 : f.WF ≤ 5498080
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan58 540000000000000000 _ _ gapPlan58_q1 f seed (by change 5494814≤f.WF; omega) (by change f.WF≤5498080; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan58 1080000000000000000 _ _ gapPlan58_q2 f seed (by change 5494814≤f.WF; omega) (by change f.WF≤5498080; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5501013 : f.WF ≤ 5501013
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan59 540000000000000000 _ _ gapPlan59_q1 f seed (by change 5498081≤f.WF; omega) (by change f.WF≤5501013; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan59 1080000000000000000 _ _ gapPlan59_q2 f seed (by change 5498081≤f.WF; omega) (by change f.WF≤5501013; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan60 540000000000000000 _ _ gapPlan60_q1 f seed (by change 5501014≤f.WF; omega) (by change f.WF≤5503636; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan60 1080000000000000000 _ _ gapPlan60_q2 f seed (by change 5501014≤f.WF; omega) (by change f.WF≤5503636; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5508114 : f.WF ≤ 5508114
          ·
            by_cases h_5505975 : f.WF ≤ 5505975
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan61 540000000000000000 _ _ gapPlan61_q1 f seed (by change 5503637≤f.WF; omega) (by change f.WF≤5505975; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan61 1080000000000000000 _ _ gapPlan61_q2 f seed (by change 5503637≤f.WF; omega) (by change f.WF≤5505975; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan62 540000000000000000 _ _ gapPlan62_q1 f seed (by change 5505976≤f.WF; omega) (by change f.WF≤5508114; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan62 1080000000000000000 _ _ gapPlan62_q2 f seed (by change 5505976≤f.WF; omega) (by change f.WF≤5508114; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5510014 : f.WF ≤ 5510014
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan63 540000000000000000 _ _ gapPlan63_q1 f seed (by change 5508115≤f.WF; omega) (by change f.WF≤5510014; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan63 1080000000000000000 _ _ gapPlan63_q2 f seed (by change 5508115≤f.WF; omega) (by change f.WF≤5510014; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan64 540000000000000000 _ _ gapPlan64_q1 f seed (by change 5510015≤f.WF; omega) (by change f.WF≤5511776; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan64 1080000000000000000 _ _ gapPlan64_q2 f seed (by change 5510015≤f.WF; omega) (by change f.WF≤5511776; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h_5524974 : f.WF ≤ 5524974
    ·
      by_cases h_5520480 : f.WF ≤ 5520480
      ·
        by_cases h_5516154 : f.WF ≤ 5516154
        ·
          by_cases h_5513410 : f.WF ≤ 5513410
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan65 540000000000000000 _ _ gapPlan65_q1 f seed (by change 5511777≤f.WF; omega) (by change f.WF≤5513410; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan65 1080000000000000000 _ _ gapPlan65_q2 f seed (by change 5511777≤f.WF; omega) (by change f.WF≤5513410; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5514846 : f.WF ≤ 5514846
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan66 540000000000000000 _ _ gapPlan66_q1 f seed (by change 5513411≤f.WF; omega) (by change f.WF≤5514846; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan66 1080000000000000000 _ _ gapPlan66_q2 f seed (by change 5513411≤f.WF; omega) (by change f.WF≤5514846; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan67 540000000000000000 _ _ gapPlan67_q1 f seed (by change 5514847≤f.WF; omega) (by change f.WF≤5516154; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan67 1080000000000000000 _ _ gapPlan67_q2 f seed (by change 5514847≤f.WF; omega) (by change f.WF≤5516154; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5518492 : f.WF ≤ 5518492
          ·
            by_cases h_5517367 : f.WF ≤ 5517367
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan68 540000000000000000 _ _ gapPlan68_q1 f seed (by change 5516155≤f.WF; omega) (by change f.WF≤5517367; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan68 1080000000000000000 _ _ gapPlan68_q2 f seed (by change 5516155≤f.WF; omega) (by change f.WF≤5517367; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan69 540000000000000000 _ _ gapPlan69_q1 f seed (by change 5517368≤f.WF; omega) (by change f.WF≤5518492; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan69 1080000000000000000 _ _ gapPlan69_q2 f seed (by change 5517368≤f.WF; omega) (by change f.WF≤5518492; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5519535 : f.WF ≤ 5519535
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan70 540000000000000000 _ _ gapPlan70_q1 f seed (by change 5518493≤f.WF; omega) (by change f.WF≤5519535; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan70 1080000000000000000 _ _ gapPlan70_q2 f seed (by change 5518493≤f.WF; omega) (by change f.WF≤5519535; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan71 540000000000000000 _ _ gapPlan71_q1 f seed (by change 5519536≤f.WF; omega) (by change f.WF≤5520480; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan71 1080000000000000000 _ _ gapPlan71_q2 f seed (by change 5519536≤f.WF; omega) (by change f.WF≤5520480; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5522717 : f.WF ≤ 5522717
        ·
          by_cases h_5521306 : f.WF ≤ 5521306
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan72 540000000000000000 _ _ gapPlan72_q1 f seed (by change 5520481≤f.WF; omega) (by change f.WF≤5521306; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan72 1080000000000000000 _ _ gapPlan72_q2 f seed (by change 5520481≤f.WF; omega) (by change f.WF≤5521306; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5522038 : f.WF ≤ 5522038
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan73 540000000000000000 _ _ gapPlan73_q1 f seed (by change 5521307≤f.WF; omega) (by change f.WF≤5522038; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan73 1080000000000000000 _ _ gapPlan73_q2 f seed (by change 5521307≤f.WF; omega) (by change f.WF≤5522038; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan74 540000000000000000 _ _ gapPlan74_q1 f seed (by change 5522039≤f.WF; omega) (by change f.WF≤5522717; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan74 1080000000000000000 _ _ gapPlan74_q2 f seed (by change 5522039≤f.WF; omega) (by change f.WF≤5522717; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5523931 : f.WF ≤ 5523931
          ·
            by_cases h_5523347 : f.WF ≤ 5523347
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan75 540000000000000000 _ _ gapPlan75_q1 f seed (by change 5522718≤f.WF; omega) (by change f.WF≤5523347; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan75 1080000000000000000 _ _ gapPlan75_q2 f seed (by change 5522718≤f.WF; omega) (by change f.WF≤5523347; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan76 540000000000000000 _ _ gapPlan76_q1 f seed (by change 5523348≤f.WF; omega) (by change f.WF≤5523931; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan76 1080000000000000000 _ _ gapPlan76_q2 f seed (by change 5523348≤f.WF; omega) (by change f.WF≤5523931; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5524472 : f.WF ≤ 5524472
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan77 540000000000000000 _ _ gapPlan77_q1 f seed (by change 5523932≤f.WF; omega) (by change f.WF≤5524472; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan77 1080000000000000000 _ _ gapPlan77_q2 f seed (by change 5523932≤f.WF; omega) (by change f.WF≤5524472; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan78 540000000000000000 _ _ gapPlan78_q1 f seed (by change 5524473≤f.WF; omega) (by change f.WF≤5524974; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan78 1080000000000000000 _ _ gapPlan78_q2 f seed (by change 5524473≤f.WF; omega) (by change f.WF≤5524974; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h_5534497 : f.WF ≤ 5534497
      ·
        by_cases h_5526606 : f.WF ≤ 5526606
        ·
          by_cases h_5525439 : f.WF ≤ 5525439
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan79 540000000000000000 _ _ gapPlan79_q1 f seed (by change 5524975≤f.WF; omega) (by change f.WF≤5525439; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan79 1080000000000000000 _ _ gapPlan79_q2 f seed (by change 5524975≤f.WF; omega) (by change f.WF≤5525439; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5525870 : f.WF ≤ 5525870
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan80 540000000000000000 _ _ gapPlan80_q1 f seed (by change 5525440≤f.WF; omega) (by change f.WF≤5525870; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan80 1080000000000000000 _ _ gapPlan80_q2 f seed (by change 5525440≤f.WF; omega) (by change f.WF≤5525870; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan81 540000000000000000 _ _ gapPlan81_q1 f seed (by change 5525871≤f.WF; omega) (by change f.WF≤5526606; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan81 1080000000000000000 _ _ gapPlan81_q2 f seed (by change 5525871≤f.WF; omega) (by change f.WF≤5526606; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5529182 : f.WF ≤ 5529182
          ·
            by_cases h_5527663 : f.WF ≤ 5527663
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan82 540000000000000000 _ _ gapPlan82_q1 f seed (by change 5526607≤f.WF; omega) (by change f.WF≤5527663; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan82 1080000000000000000 _ _ gapPlan82_q2 f seed (by change 5526607≤f.WF; omega) (by change f.WF≤5527663; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan83 540000000000000000 _ _ gapPlan83_q1 f seed (by change 5527664≤f.WF; omega) (by change f.WF≤5529182; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan83 1080000000000000000 _ _ gapPlan83_q2 f seed (by change 5527664≤f.WF; omega) (by change f.WF≤5529182; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5531363 : f.WF ≤ 5531363
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan84 540000000000000000 _ _ gapPlan84_q1 f seed (by change 5529183≤f.WF; omega) (by change f.WF≤5531363; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan84 1080000000000000000 _ _ gapPlan84_q2 f seed (by change 5529183≤f.WF; omega) (by change f.WF≤5531363; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan85 540000000000000000 _ _ gapPlan85_q1 f seed (by change 5531364≤f.WF; omega) (by change f.WF≤5534497; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan85 1080000000000000000 _ _ gapPlan85_q2 f seed (by change 5531364≤f.WF; omega) (by change f.WF≤5534497; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h_5554770 : f.WF ≤ 5554770
        ·
          by_cases h_5538999 : f.WF ≤ 5538999
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) gapPlan86 540000000000000000 _ _ gapPlan86_q1 f seed (by change 5534498≤f.WF; omega) (by change f.WF≤5538999; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) gapPlan86 1080000000000000000 _ _ gapPlan86_q2 f seed (by change 5534498≤f.WF; omega) (by change f.WF≤5538999; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5545465 : f.WF ≤ 5545465
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan87 540000000000000000 _ _ gapPlan87_q1 f seed (by change 5539000≤f.WF; omega) (by change f.WF≤5545465; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan87 1080000000000000000 _ _ gapPlan87_q2 f seed (by change 5539000≤f.WF; omega) (by change f.WF≤5545465; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan88 540000000000000000 _ _ gapPlan88_q1 f seed (by change 5545466≤f.WF; omega) (by change f.WF≤5554770; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan88 1080000000000000000 _ _ gapPlan88_q2 f seed (by change 5545466≤f.WF; omega) (by change f.WF≤5554770; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h_5692018 : f.WF ≤ 5692018
          ·
            by_cases h_5602017 : f.WF ≤ 5602017
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan89 540000000000000000 _ _ gapPlan89_q1 f seed (by change 5554771≤f.WF; omega) (by change f.WF≤5602017; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan89 1080000000000000000 _ _ gapPlan89_q2 f seed (by change 5554771≤f.WF; omega) (by change f.WF≤5602017; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan90 540000000000000000 _ _ gapPlan90_q1 f seed (by change 5602018≤f.WF; omega) (by change f.WF≤5692018; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan90 1080000000000000000 _ _ gapPlan90_q2 f seed (by change 5602018≤f.WF; omega) (by change f.WF≤5692018; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h_5782019 : f.WF ≤ 5782019
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan91 540000000000000000 _ _ gapPlan91_q1 f seed (by change 5692019≤f.WF; omega) (by change f.WF≤5782019; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan91 1080000000000000000 _ _ gapPlan91_q2 f seed (by change 5692019≤f.WF; omega) (by change f.WF≤5782019; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) gapPlan92 540000000000000000 _ _ gapPlan92_q1 f seed (by change 5782020≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) gapPlan92 1080000000000000000 _ _ gapPlan92_q2 f seed (by change 5782020≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap

theorem band2OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 21119)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 32500 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 8000 := by
  by_cases h_5511776 : f.WF ≤ 5511776
  ·
    by_cases h_5459431 : f.WF ≤ 5459431
    ·
      by_cases h_5387115 : f.WF ≤ 5387115
      ·
        by_cases h_5310931 : f.WF ≤ 5310931
        ·
          by_cases h_5256514 : f.WF ≤ 5256514
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan37 _ _ gapPlan37_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5256514; omega) ncap S Az deg onF many agree forced gap).trans gapPlan37_deg
          ·
            by_cases h_5285310 : f.WF ≤ 5285310
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan38 _ _ gapPlan38_q1 (by decide) f lift seed (by change 5256515≤f.WF; omega) (by change f.WF≤5285310; omega) ncap S Az deg onF many agree forced gap).trans gapPlan38_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan39 _ _ gapPlan39_q1 (by decide) f lift seed (by change 5285311≤f.WF; omega) (by change f.WF≤5310931; omega) ncap S Az deg onF many agree forced gap).trans gapPlan39_deg
        ·
          by_cases h_5353765 : f.WF ≤ 5353765
          ·
            by_cases h_5333658 : f.WF ≤ 5333658
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan40 _ _ gapPlan40_q1 (by decide) f lift seed (by change 5310932≤f.WF; omega) (by change f.WF≤5333658; omega) ncap S Az deg onF many agree forced gap).trans gapPlan40_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan41 _ _ gapPlan41_q1 (by decide) f lift seed (by change 5333659≤f.WF; omega) (by change f.WF≤5353765; omega) ncap S Az deg onF many agree forced gap).trans gapPlan41_deg
          ·
            by_cases h_5371492 : f.WF ≤ 5371492
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan42 _ _ gapPlan42_q1 (by decide) f lift seed (by change 5353766≤f.WF; omega) (by change f.WF≤5371492; omega) ncap S Az deg onF many agree forced gap).trans gapPlan42_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan43 _ _ gapPlan43_q1 (by decide) f lift seed (by change 5371493≤f.WF; omega) (by change f.WF≤5387115; omega) ncap S Az deg onF many agree forced gap).trans gapPlan43_deg
      ·
        by_cases h_5424371 : f.WF ≤ 5424371
        ·
          by_cases h_5400843 : f.WF ≤ 5400843
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan44 _ _ gapPlan44_q1 (by decide) f lift seed (by change 5387116≤f.WF; omega) (by change f.WF≤5400843; omega) ncap S Az deg onF many agree forced gap).trans gapPlan44_deg
          ·
            by_cases h_5413180 : f.WF ≤ 5413180
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan45 _ _ gapPlan45_q1 (by decide) f lift seed (by change 5400844≤f.WF; omega) (by change f.WF≤5413180; omega) ncap S Az deg onF many agree forced gap).trans gapPlan45_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan46 _ _ gapPlan46_q1 (by decide) f lift seed (by change 5413181≤f.WF; omega) (by change f.WF≤5424371; omega) ncap S Az deg onF many agree forced gap).trans gapPlan46_deg
        ·
          by_cases h_5443651 : f.WF ≤ 5443651
          ·
            by_cases h_5434502 : f.WF ≤ 5434502
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan47 _ _ gapPlan47_q1 (by decide) f lift seed (by change 5424372≤f.WF; omega) (by change f.WF≤5434502; omega) ncap S Az deg onF many agree forced gap).trans gapPlan47_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan48 _ _ gapPlan48_q1 (by decide) f lift seed (by change 5434503≤f.WF; omega) (by change f.WF≤5443651; omega) ncap S Az deg onF many agree forced gap).trans gapPlan48_deg
          ·
            by_cases h_5451938 : f.WF ≤ 5451938
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan49 _ _ gapPlan49_q1 (by decide) f lift seed (by change 5443652≤f.WF; omega) (by change f.WF≤5451938; omega) ncap S Az deg onF many agree forced gap).trans gapPlan49_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan50 _ _ gapPlan50_q1 (by decide) f lift seed (by change 5451939≤f.WF; omega) (by change f.WF≤5459431; omega) ncap S Az deg onF many agree forced gap).trans gapPlan50_deg
    ·
      by_cases h_5494813 : f.WF ≤ 5494813
      ·
        by_cases h_5477752 : f.WF ≤ 5477752
        ·
          by_cases h_5466193 : f.WF ≤ 5466193
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan51 _ _ gapPlan51_q1 (by decide) f lift seed (by change 5459432≤f.WF; omega) (by change f.WF≤5466193; omega) ncap S Az deg onF many agree forced gap).trans gapPlan51_deg
          ·
            by_cases h_5472280 : f.WF ≤ 5472280
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan52 _ _ gapPlan52_q1 (by decide) f lift seed (by change 5466194≤f.WF; omega) (by change f.WF≤5472280; omega) ncap S Az deg onF many agree forced gap).trans gapPlan52_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan53 _ _ gapPlan53_q1 (by decide) f lift seed (by change 5472281≤f.WF; omega) (by change f.WF≤5477752; omega) ncap S Az deg onF many agree forced gap).trans gapPlan53_deg
        ·
          by_cases h_5487171 : f.WF ≤ 5487171
          ·
            by_cases h_5482699 : f.WF ≤ 5482699
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan54 _ _ gapPlan54_q1 (by decide) f lift seed (by change 5477753≤f.WF; omega) (by change f.WF≤5482699; omega) ncap S Az deg onF many agree forced gap).trans gapPlan54_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan55 _ _ gapPlan55_q1 (by decide) f lift seed (by change 5482700≤f.WF; omega) (by change f.WF≤5487171; omega) ncap S Az deg onF many agree forced gap).trans gapPlan55_deg
          ·
            by_cases h_5491196 : f.WF ≤ 5491196
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan56 _ _ gapPlan56_q1 (by decide) f lift seed (by change 5487172≤f.WF; omega) (by change f.WF≤5491196; omega) ncap S Az deg onF many agree forced gap).trans gapPlan56_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan57 _ _ gapPlan57_q1 (by decide) f lift seed (by change 5491197≤f.WF; omega) (by change f.WF≤5494813; omega) ncap S Az deg onF many agree forced gap).trans gapPlan57_deg
      ·
        by_cases h_5503636 : f.WF ≤ 5503636
        ·
          by_cases h_5498080 : f.WF ≤ 5498080
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan58 _ _ gapPlan58_q1 (by decide) f lift seed (by change 5494814≤f.WF; omega) (by change f.WF≤5498080; omega) ncap S Az deg onF many agree forced gap).trans gapPlan58_deg
          ·
            by_cases h_5501013 : f.WF ≤ 5501013
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan59 _ _ gapPlan59_q1 (by decide) f lift seed (by change 5498081≤f.WF; omega) (by change f.WF≤5501013; omega) ncap S Az deg onF many agree forced gap).trans gapPlan59_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan60 _ _ gapPlan60_q1 (by decide) f lift seed (by change 5501014≤f.WF; omega) (by change f.WF≤5503636; omega) ncap S Az deg onF many agree forced gap).trans gapPlan60_deg
        ·
          by_cases h_5508114 : f.WF ≤ 5508114
          ·
            by_cases h_5505975 : f.WF ≤ 5505975
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan61 _ _ gapPlan61_q1 (by decide) f lift seed (by change 5503637≤f.WF; omega) (by change f.WF≤5505975; omega) ncap S Az deg onF many agree forced gap).trans gapPlan61_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan62 _ _ gapPlan62_q1 (by decide) f lift seed (by change 5505976≤f.WF; omega) (by change f.WF≤5508114; omega) ncap S Az deg onF many agree forced gap).trans gapPlan62_deg
          ·
            by_cases h_5510014 : f.WF ≤ 5510014
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan63 _ _ gapPlan63_q1 (by decide) f lift seed (by change 5508115≤f.WF; omega) (by change f.WF≤5510014; omega) ncap S Az deg onF many agree forced gap).trans gapPlan63_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan64 _ _ gapPlan64_q1 (by decide) f lift seed (by change 5510015≤f.WF; omega) (by change f.WF≤5511776; omega) ncap S Az deg onF many agree forced gap).trans gapPlan64_deg
  ·
    by_cases h_5524974 : f.WF ≤ 5524974
    ·
      by_cases h_5520480 : f.WF ≤ 5520480
      ·
        by_cases h_5516154 : f.WF ≤ 5516154
        ·
          by_cases h_5513410 : f.WF ≤ 5513410
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan65 _ _ gapPlan65_q1 (by decide) f lift seed (by change 5511777≤f.WF; omega) (by change f.WF≤5513410; omega) ncap S Az deg onF many agree forced gap).trans gapPlan65_deg
          ·
            by_cases h_5514846 : f.WF ≤ 5514846
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan66 _ _ gapPlan66_q1 (by decide) f lift seed (by change 5513411≤f.WF; omega) (by change f.WF≤5514846; omega) ncap S Az deg onF many agree forced gap).trans gapPlan66_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan67 _ _ gapPlan67_q1 (by decide) f lift seed (by change 5514847≤f.WF; omega) (by change f.WF≤5516154; omega) ncap S Az deg onF many agree forced gap).trans gapPlan67_deg
        ·
          by_cases h_5518492 : f.WF ≤ 5518492
          ·
            by_cases h_5517367 : f.WF ≤ 5517367
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan68 _ _ gapPlan68_q1 (by decide) f lift seed (by change 5516155≤f.WF; omega) (by change f.WF≤5517367; omega) ncap S Az deg onF many agree forced gap).trans gapPlan68_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan69 _ _ gapPlan69_q1 (by decide) f lift seed (by change 5517368≤f.WF; omega) (by change f.WF≤5518492; omega) ncap S Az deg onF many agree forced gap).trans gapPlan69_deg
          ·
            by_cases h_5519535 : f.WF ≤ 5519535
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan70 _ _ gapPlan70_q1 (by decide) f lift seed (by change 5518493≤f.WF; omega) (by change f.WF≤5519535; omega) ncap S Az deg onF many agree forced gap).trans gapPlan70_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan71 _ _ gapPlan71_q1 (by decide) f lift seed (by change 5519536≤f.WF; omega) (by change f.WF≤5520480; omega) ncap S Az deg onF many agree forced gap).trans gapPlan71_deg
      ·
        by_cases h_5522717 : f.WF ≤ 5522717
        ·
          by_cases h_5521306 : f.WF ≤ 5521306
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan72 _ _ gapPlan72_q1 (by decide) f lift seed (by change 5520481≤f.WF; omega) (by change f.WF≤5521306; omega) ncap S Az deg onF many agree forced gap).trans gapPlan72_deg
          ·
            by_cases h_5522038 : f.WF ≤ 5522038
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan73 _ _ gapPlan73_q1 (by decide) f lift seed (by change 5521307≤f.WF; omega) (by change f.WF≤5522038; omega) ncap S Az deg onF many agree forced gap).trans gapPlan73_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan74 _ _ gapPlan74_q1 (by decide) f lift seed (by change 5522039≤f.WF; omega) (by change f.WF≤5522717; omega) ncap S Az deg onF many agree forced gap).trans gapPlan74_deg
        ·
          by_cases h_5523931 : f.WF ≤ 5523931
          ·
            by_cases h_5523347 : f.WF ≤ 5523347
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan75 _ _ gapPlan75_q1 (by decide) f lift seed (by change 5522718≤f.WF; omega) (by change f.WF≤5523347; omega) ncap S Az deg onF many agree forced gap).trans gapPlan75_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan76 _ _ gapPlan76_q1 (by decide) f lift seed (by change 5523348≤f.WF; omega) (by change f.WF≤5523931; omega) ncap S Az deg onF many agree forced gap).trans gapPlan76_deg
          ·
            by_cases h_5524472 : f.WF ≤ 5524472
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan77 _ _ gapPlan77_q1 (by decide) f lift seed (by change 5523932≤f.WF; omega) (by change f.WF≤5524472; omega) ncap S Az deg onF many agree forced gap).trans gapPlan77_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan78 _ _ gapPlan78_q1 (by decide) f lift seed (by change 5524473≤f.WF; omega) (by change f.WF≤5524974; omega) ncap S Az deg onF many agree forced gap).trans gapPlan78_deg
    ·
      by_cases h_5534497 : f.WF ≤ 5534497
      ·
        by_cases h_5526606 : f.WF ≤ 5526606
        ·
          by_cases h_5525439 : f.WF ≤ 5525439
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan79 _ _ gapPlan79_q1 (by decide) f lift seed (by change 5524975≤f.WF; omega) (by change f.WF≤5525439; omega) ncap S Az deg onF many agree forced gap).trans gapPlan79_deg
          ·
            by_cases h_5525870 : f.WF ≤ 5525870
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan80 _ _ gapPlan80_q1 (by decide) f lift seed (by change 5525440≤f.WF; omega) (by change f.WF≤5525870; omega) ncap S Az deg onF many agree forced gap).trans gapPlan80_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan81 _ _ gapPlan81_q1 (by decide) f lift seed (by change 5525871≤f.WF; omega) (by change f.WF≤5526606; omega) ncap S Az deg onF many agree forced gap).trans gapPlan81_deg
        ·
          by_cases h_5529182 : f.WF ≤ 5529182
          ·
            by_cases h_5527663 : f.WF ≤ 5527663
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan82 _ _ gapPlan82_q1 (by decide) f lift seed (by change 5526607≤f.WF; omega) (by change f.WF≤5527663; omega) ncap S Az deg onF many agree forced gap).trans gapPlan82_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan83 _ _ gapPlan83_q1 (by decide) f lift seed (by change 5527664≤f.WF; omega) (by change f.WF≤5529182; omega) ncap S Az deg onF many agree forced gap).trans gapPlan83_deg
          ·
            by_cases h_5531363 : f.WF ≤ 5531363
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan84 _ _ gapPlan84_q1 (by decide) f lift seed (by change 5529183≤f.WF; omega) (by change f.WF≤5531363; omega) ncap S Az deg onF many agree forced gap).trans gapPlan84_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan85 _ _ gapPlan85_q1 (by decide) f lift seed (by change 5531364≤f.WF; omega) (by change f.WF≤5534497; omega) ncap S Az deg onF many agree forced gap).trans gapPlan85_deg
      ·
        by_cases h_5554770 : f.WF ≤ 5554770
        ·
          by_cases h_5538999 : f.WF ≤ 5538999
          ·
            exact (B6412ExactScalar.scalar_of_ticket gapPlan86 _ _ gapPlan86_q1 (by decide) f lift seed (by change 5534498≤f.WF; omega) (by change f.WF≤5538999; omega) ncap S Az deg onF many agree forced gap).trans gapPlan86_deg
          ·
            by_cases h_5545465 : f.WF ≤ 5545465
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan87 _ _ gapPlan87_q1 (by decide) f lift seed (by change 5539000≤f.WF; omega) (by change f.WF≤5545465; omega) ncap S Az deg onF many agree forced gap).trans gapPlan87_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan88 _ _ gapPlan88_q1 (by decide) f lift seed (by change 5545466≤f.WF; omega) (by change f.WF≤5554770; omega) ncap S Az deg onF many agree forced gap).trans gapPlan88_deg
        ·
          by_cases h_5692018 : f.WF ≤ 5692018
          ·
            by_cases h_5602017 : f.WF ≤ 5602017
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan89 _ _ gapPlan89_q1 (by decide) f lift seed (by change 5554771≤f.WF; omega) (by change f.WF≤5602017; omega) ncap S Az deg onF many agree forced gap).trans gapPlan89_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan90 _ _ gapPlan90_q1 (by decide) f lift seed (by change 5602018≤f.WF; omega) (by change f.WF≤5692018; omega) ncap S Az deg onF many agree forced gap).trans gapPlan90_deg
          ·
            by_cases h_5782019 : f.WF ≤ 5782019
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan91 _ _ gapPlan91_q1 (by decide) f lift seed (by change 5692019≤f.WF; omega) (by change f.WF≤5782019; omega) ncap S Az deg onF many agree forced gap).trans gapPlan91_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket gapPlan92 _ _ gapPlan92_q1 (by decide) f lift seed (by change 5782020≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S Az deg onF many agree forced gap).trans gapPlan92_deg

end ProximityPrize.SubmissionBinaryLower.B6412GapBank
