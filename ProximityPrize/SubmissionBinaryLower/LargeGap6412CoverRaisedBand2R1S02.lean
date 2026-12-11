import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank17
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
theorem RaisedBand2R1S02Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5522170≤f.WF) (high : f.WF≤5523449)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481948≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,27500≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤200490000000000000*q := by
  by_cases split5522425 : f.WF≤5522425
  ·
    by_cases split5522297 : f.WF≤5522297
    ·
      rcases hq with rfl|rfl
      · exact labels_of_ticket (Or.inl rfl) gapPlan350 _ _ _ gapPlan350_q1 f seed (by change 5522170≤f.WF; omega) (by change f.WF≤5522297; omega) ncap S P Az deg onF many agree bad forced gap
      · exact labels_of_ticket (Or.inr rfl) gapPlan350 _ _ _ gapPlan350_q2 f seed (by change 5522170≤f.WF; omega) (by change f.WF≤5522297; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      rcases hq with rfl|rfl
      · exact labels_of_ticket (Or.inl rfl) gapPlan351 _ _ _ gapPlan351_q1 f seed (by change 5522298≤f.WF; omega) (by change f.WF≤5522425; omega) ncap S P Az deg onF many agree bad forced gap
      · exact labels_of_ticket (Or.inr rfl) gapPlan351 _ _ _ gapPlan351_q2 f seed (by change 5522298≤f.WF; omega) (by change f.WF≤5522425; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5522681 : f.WF≤5522681
    ·
      rcases hq with rfl|rfl
      · exact labels_of_ticket (Or.inl rfl) gapPlan352 _ _ _ gapPlan352_q1 f seed (by change 5522426≤f.WF; omega) (by change f.WF≤5522681; omega) ncap S P Az deg onF many agree bad forced gap
      · exact labels_of_ticket (Or.inr rfl) gapPlan352 _ _ _ gapPlan352_q2 f seed (by change 5522426≤f.WF; omega) (by change f.WF≤5522681; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5522937 : f.WF≤5522937
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan353 _ _ _ gapPlan353_q1 f seed (by change 5522682≤f.WF; omega) (by change f.WF≤5522937; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan353 _ _ _ gapPlan353_q2 f seed (by change 5522682≤f.WF; omega) (by change f.WF≤5522937; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan354 _ _ _ gapPlan354_q1 f seed (by change 5522938≤f.WF; omega) (by change f.WF≤5523449; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan354 _ _ _ gapPlan354_q2 f seed (by change 5522938≤f.WF; omega) (by change f.WF≤5523449; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem RaisedBand2R1S02Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5522170 ≤ f.WF) (high : f.WF ≤ 5523449)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27500 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5522425 : f.WF≤5522425
  ·
    by_cases split5522297 : f.WF≤5522297
    ·
      exact (B6412ExactScalar.scalar_of_ticket gapPlan350 _ _ gapPlan350_q1 (by decide) f lift seed (by change 5522170≤f.WF; omega) (by change f.WF≤5522297; omega) ncap S Az deg onF many agree forced gap).trans gapPlan350_deg
    ·
      exact (B6412ExactScalar.scalar_of_ticket gapPlan351 _ _ gapPlan351_q1 (by decide) f lift seed (by change 5522298≤f.WF; omega) (by change f.WF≤5522425; omega) ncap S Az deg onF many agree forced gap).trans gapPlan351_deg
  ·
    by_cases split5522681 : f.WF≤5522681
    ·
      exact (B6412ExactScalar.scalar_of_ticket gapPlan352 _ _ gapPlan352_q1 (by decide) f lift seed (by change 5522426≤f.WF; omega) (by change f.WF≤5522681; omega) ncap S Az deg onF many agree forced gap).trans gapPlan352_deg
    ·
      by_cases split5522937 : f.WF≤5522937
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan353 _ _ gapPlan353_q1 (by decide) f lift seed (by change 5522682≤f.WF; omega) (by change f.WF≤5522937; omega) ncap S Az deg onF many agree forced gap).trans gapPlan353_deg
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan354 _ _ gapPlan354_q1 (by decide) f lift seed (by change 5522938≤f.WF; omega) (by change f.WF≤5523449; omega) ncap S Az deg onF many agree forced gap).trans gapPlan354_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
