import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank14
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
theorem OriginalBand2R2S03Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5829626≤f.WF) (high : f.WF≤5872020)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481948≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,27000≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤199999000000000000*q := by
  by_cases split5854201 : f.WF≤5854201
  ·
    by_cases split5837817 : f.WF≤5837817
    ·
      rcases hq with rfl|rfl
      · exact labels_of_ticket (Or.inl rfl) gapPlan288 _ _ _ gapPlan288_q1 f seed (by change 5829626≤f.WF; omega) (by change f.WF≤5837817; omega) ncap S P Az deg onF many agree bad forced gap
      · exact labels_of_ticket (Or.inr rfl) gapPlan288 _ _ _ gapPlan288_q2 f seed (by change 5829626≤f.WF; omega) (by change f.WF≤5837817; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5846009 : f.WF≤5846009
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan289 _ _ _ gapPlan289_q1 f seed (by change 5837818≤f.WF; omega) (by change f.WF≤5846009; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan289 _ _ _ gapPlan289_q2 f seed (by change 5837818≤f.WF; omega) (by change f.WF≤5846009; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan290 _ _ _ gapPlan290_q1 f seed (by change 5846010≤f.WF; omega) (by change f.WF≤5854201; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan290 _ _ _ gapPlan290_q2 f seed (by change 5846010≤f.WF; omega) (by change f.WF≤5854201; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5862393 : f.WF≤5862393
    ·
      rcases hq with rfl|rfl
      · exact labels_of_ticket (Or.inl rfl) gapPlan291 _ _ _ gapPlan291_q1 f seed (by change 5854202≤f.WF; omega) (by change f.WF≤5862393; omega) ncap S P Az deg onF many agree bad forced gap
      · exact labels_of_ticket (Or.inr rfl) gapPlan291 _ _ _ gapPlan291_q2 f seed (by change 5854202≤f.WF; omega) (by change f.WF≤5862393; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5870585 : f.WF≤5870585
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan292 _ _ _ gapPlan292_q1 f seed (by change 5862394≤f.WF; omega) (by change f.WF≤5870585; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan292 _ _ _ gapPlan292_q2 f seed (by change 5862394≤f.WF; omega) (by change f.WF≤5870585; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan293 _ _ _ gapPlan293_q1 f seed (by change 5870586≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan293 _ _ _ gapPlan293_q2 f seed (by change 5870586≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R2S03Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5829626 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5854201 : f.WF≤5854201
  ·
    by_cases split5837817 : f.WF≤5837817
    ·
      exact (B6412ExactScalar.scalar_of_ticket gapPlan288 _ _ gapPlan288_q1 (by decide) f lift seed (by change 5829626≤f.WF; omega) (by change f.WF≤5837817; omega) ncap S Az deg onF many agree forced gap).trans gapPlan288_deg
    ·
      by_cases split5846009 : f.WF≤5846009
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan289 _ _ gapPlan289_q1 (by decide) f lift seed (by change 5837818≤f.WF; omega) (by change f.WF≤5846009; omega) ncap S Az deg onF many agree forced gap).trans gapPlan289_deg
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan290 _ _ gapPlan290_q1 (by decide) f lift seed (by change 5846010≤f.WF; omega) (by change f.WF≤5854201; omega) ncap S Az deg onF many agree forced gap).trans gapPlan290_deg
  ·
    by_cases split5862393 : f.WF≤5862393
    ·
      exact (B6412ExactScalar.scalar_of_ticket gapPlan291 _ _ gapPlan291_q1 (by decide) f lift seed (by change 5854202≤f.WF; omega) (by change f.WF≤5862393; omega) ncap S Az deg onF many agree forced gap).trans gapPlan291_deg
    ·
      by_cases split5870585 : f.WF≤5870585
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan292 _ _ gapPlan292_q1 (by decide) f lift seed (by change 5862394≤f.WF; omega) (by change f.WF≤5870585; omega) ncap S Az deg onF many agree forced gap).trans gapPlan292_deg
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan293 _ _ gapPlan293_q1 (by decide) f lift seed (by change 5870586≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S Az deg onF many agree forced gap).trans gapPlan293_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
