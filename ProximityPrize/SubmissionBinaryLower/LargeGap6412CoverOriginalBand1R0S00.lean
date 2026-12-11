import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank00
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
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
theorem OriginalBand1R0S00Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5369849)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481948≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤199999000000000000*q := by
  by_cases split5308409 : f.WF≤5308409
  ·
    by_cases split5275641 : f.WF≤5275641
    ·
      by_cases split5259257 : f.WF≤5259257
      ·
        by_cases split5251065 : f.WF≤5251065
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan0 _ _ _ gapPlan0_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5251065; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan0 _ _ _ gapPlan0_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5251065; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan1 _ _ _ gapPlan1_q1 f seed (by change 5251066≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan1 _ _ _ gapPlan1_q2 f seed (by change 5251066≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5267449 : f.WF≤5267449
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan2 _ _ _ gapPlan2_q1 f seed (by change 5259258≤f.WF; omega) (by change f.WF≤5267449; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan2 _ _ _ gapPlan2_q2 f seed (by change 5259258≤f.WF; omega) (by change f.WF≤5267449; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan3 _ _ _ gapPlan3_q1 f seed (by change 5267450≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan3 _ _ _ gapPlan3_q2 f seed (by change 5267450≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5292025 : f.WF≤5292025
      ·
        by_cases split5283833 : f.WF≤5283833
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan4 _ _ _ gapPlan4_q1 f seed (by change 5275642≤f.WF; omega) (by change f.WF≤5283833; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan4 _ _ _ gapPlan4_q2 f seed (by change 5275642≤f.WF; omega) (by change f.WF≤5283833; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan5 _ _ _ gapPlan5_q1 f seed (by change 5283834≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan5 _ _ _ gapPlan5_q2 f seed (by change 5283834≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5300217 : f.WF≤5300217
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan6 _ _ _ gapPlan6_q1 f seed (by change 5292026≤f.WF; omega) (by change f.WF≤5300217; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan6 _ _ _ gapPlan6_q2 f seed (by change 5292026≤f.WF; omega) (by change f.WF≤5300217; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan7 _ _ _ gapPlan7_q1 f seed (by change 5300218≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan7 _ _ _ gapPlan7_q2 f seed (by change 5300218≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5341177 : f.WF≤5341177
    ·
      by_cases split5324793 : f.WF≤5324793
      ·
        by_cases split5316601 : f.WF≤5316601
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan8 _ _ _ gapPlan8_q1 f seed (by change 5308410≤f.WF; omega) (by change f.WF≤5316601; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan8 _ _ _ gapPlan8_q2 f seed (by change 5308410≤f.WF; omega) (by change f.WF≤5316601; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan9 _ _ _ gapPlan9_q1 f seed (by change 5316602≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan9 _ _ _ gapPlan9_q2 f seed (by change 5316602≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5332985 : f.WF≤5332985
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan10 _ _ _ gapPlan10_q1 f seed (by change 5324794≤f.WF; omega) (by change f.WF≤5332985; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan10 _ _ _ gapPlan10_q2 f seed (by change 5324794≤f.WF; omega) (by change f.WF≤5332985; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan11 _ _ _ gapPlan11_q1 f seed (by change 5332986≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan11 _ _ _ gapPlan11_q2 f seed (by change 5332986≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5357561 : f.WF≤5357561
      ·
        by_cases split5349369 : f.WF≤5349369
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan12 _ _ _ gapPlan12_q1 f seed (by change 5341178≤f.WF; omega) (by change f.WF≤5349369; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan12 _ _ _ gapPlan12_q2 f seed (by change 5341178≤f.WF; omega) (by change f.WF≤5349369; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan13 _ _ _ gapPlan13_q1 f seed (by change 5349370≤f.WF; omega) (by change f.WF≤5357561; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan13 _ _ _ gapPlan13_q2 f seed (by change 5349370≤f.WF; omega) (by change f.WF≤5357561; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5365753 : f.WF≤5365753
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan14 _ _ _ gapPlan14_q1 f seed (by change 5357562≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan14 _ _ _ gapPlan14_q2 f seed (by change 5357562≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan15 _ _ _ gapPlan15_q1 f seed (by change 5365754≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan15 _ _ _ gapPlan15_q2 f seed (by change 5365754≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S P Az deg onF many agree bad forced gap
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (cLiftZ G_val)
open B6412LargeGap
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem OriginalBand1R0S00Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5369849)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5308409 : f.WF≤5308409
  ·
    by_cases split5275641 : f.WF≤5275641
    ·
      by_cases split5259257 : f.WF≤5259257
      ·
        by_cases split5251065 : f.WF≤5251065
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan0 _ _ gapPlan0_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5251065; omega) ncap S Az deg onF many agree forced gap).trans gapPlan0_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan1 _ _ gapPlan1_q1 (by decide) f lift seed (by change 5251066≤f.WF; omega) (by change f.WF≤5259257; omega) ncap S Az deg onF many agree forced gap).trans gapPlan1_deg
      ·
        by_cases split5267449 : f.WF≤5267449
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan2 _ _ gapPlan2_q1 (by decide) f lift seed (by change 5259258≤f.WF; omega) (by change f.WF≤5267449; omega) ncap S Az deg onF many agree forced gap).trans gapPlan2_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan3 _ _ gapPlan3_q1 (by decide) f lift seed (by change 5267450≤f.WF; omega) (by change f.WF≤5275641; omega) ncap S Az deg onF many agree forced gap).trans gapPlan3_deg
    ·
      by_cases split5292025 : f.WF≤5292025
      ·
        by_cases split5283833 : f.WF≤5283833
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan4 _ _ gapPlan4_q1 (by decide) f lift seed (by change 5275642≤f.WF; omega) (by change f.WF≤5283833; omega) ncap S Az deg onF many agree forced gap).trans gapPlan4_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan5 _ _ gapPlan5_q1 (by decide) f lift seed (by change 5283834≤f.WF; omega) (by change f.WF≤5292025; omega) ncap S Az deg onF many agree forced gap).trans gapPlan5_deg
      ·
        by_cases split5300217 : f.WF≤5300217
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan6 _ _ gapPlan6_q1 (by decide) f lift seed (by change 5292026≤f.WF; omega) (by change f.WF≤5300217; omega) ncap S Az deg onF many agree forced gap).trans gapPlan6_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan7 _ _ gapPlan7_q1 (by decide) f lift seed (by change 5300218≤f.WF; omega) (by change f.WF≤5308409; omega) ncap S Az deg onF many agree forced gap).trans gapPlan7_deg
  ·
    by_cases split5341177 : f.WF≤5341177
    ·
      by_cases split5324793 : f.WF≤5324793
      ·
        by_cases split5316601 : f.WF≤5316601
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan8 _ _ gapPlan8_q1 (by decide) f lift seed (by change 5308410≤f.WF; omega) (by change f.WF≤5316601; omega) ncap S Az deg onF many agree forced gap).trans gapPlan8_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan9 _ _ gapPlan9_q1 (by decide) f lift seed (by change 5316602≤f.WF; omega) (by change f.WF≤5324793; omega) ncap S Az deg onF many agree forced gap).trans gapPlan9_deg
      ·
        by_cases split5332985 : f.WF≤5332985
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan10 _ _ gapPlan10_q1 (by decide) f lift seed (by change 5324794≤f.WF; omega) (by change f.WF≤5332985; omega) ncap S Az deg onF many agree forced gap).trans gapPlan10_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan11 _ _ gapPlan11_q1 (by decide) f lift seed (by change 5332986≤f.WF; omega) (by change f.WF≤5341177; omega) ncap S Az deg onF many agree forced gap).trans gapPlan11_deg
    ·
      by_cases split5357561 : f.WF≤5357561
      ·
        by_cases split5349369 : f.WF≤5349369
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan12 _ _ gapPlan12_q1 (by decide) f lift seed (by change 5341178≤f.WF; omega) (by change f.WF≤5349369; omega) ncap S Az deg onF many agree forced gap).trans gapPlan12_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan13 _ _ gapPlan13_q1 (by decide) f lift seed (by change 5349370≤f.WF; omega) (by change f.WF≤5357561; omega) ncap S Az deg onF many agree forced gap).trans gapPlan13_deg
      ·
        by_cases split5365753 : f.WF≤5365753
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan14 _ _ gapPlan14_q1 (by decide) f lift seed (by change 5357562≤f.WF; omega) (by change f.WF≤5365753; omega) ncap S Az deg onF many agree forced gap).trans gapPlan14_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan15 _ _ gapPlan15_q1 (by decide) f lift seed (by change 5365754≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S Az deg onF many agree forced gap).trans gapPlan15_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
