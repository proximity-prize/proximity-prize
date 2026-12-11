import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank03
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
theorem OriginalBand1R0S04Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5449210≤f.WF) (high : f.WF≤5450745)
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
  by_cases split5450233 : f.WF≤5450233
  ·
    by_cases split5449721 : f.WF≤5449721
    ·
      by_cases split5449465 : f.WF≤5449465
      ·
        by_cases split5449337 : f.WF≤5449337
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan64 _ _ _ gapPlan64_q1 f seed (by change 5449210≤f.WF; omega) (by change f.WF≤5449337; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan64 _ _ _ gapPlan64_q2 f seed (by change 5449210≤f.WF; omega) (by change f.WF≤5449337; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan65 _ _ _ gapPlan65_q1 f seed (by change 5449338≤f.WF; omega) (by change f.WF≤5449465; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan65 _ _ _ gapPlan65_q2 f seed (by change 5449338≤f.WF; omega) (by change f.WF≤5449465; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5449593 : f.WF≤5449593
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan66 _ _ _ gapPlan66_q1 f seed (by change 5449466≤f.WF; omega) (by change f.WF≤5449593; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan66 _ _ _ gapPlan66_q2 f seed (by change 5449466≤f.WF; omega) (by change f.WF≤5449593; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan67 _ _ _ gapPlan67_q1 f seed (by change 5449594≤f.WF; omega) (by change f.WF≤5449721; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan67 _ _ _ gapPlan67_q2 f seed (by change 5449594≤f.WF; omega) (by change f.WF≤5449721; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5449977 : f.WF≤5449977
      ·
        by_cases split5449849 : f.WF≤5449849
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan68 _ _ _ gapPlan68_q1 f seed (by change 5449722≤f.WF; omega) (by change f.WF≤5449849; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan68 _ _ _ gapPlan68_q2 f seed (by change 5449722≤f.WF; omega) (by change f.WF≤5449849; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan69 _ _ _ gapPlan69_q1 f seed (by change 5449850≤f.WF; omega) (by change f.WF≤5449977; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan69 _ _ _ gapPlan69_q2 f seed (by change 5449850≤f.WF; omega) (by change f.WF≤5449977; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5450105 : f.WF≤5450105
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan70 _ _ _ gapPlan70_q1 f seed (by change 5449978≤f.WF; omega) (by change f.WF≤5450105; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan70 _ _ _ gapPlan70_q2 f seed (by change 5449978≤f.WF; omega) (by change f.WF≤5450105; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan71 _ _ _ gapPlan71_q1 f seed (by change 5450106≤f.WF; omega) (by change f.WF≤5450233; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan71 _ _ _ gapPlan71_q2 f seed (by change 5450106≤f.WF; omega) (by change f.WF≤5450233; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5450489 : f.WF≤5450489
    ·
      by_cases split5450361 : f.WF≤5450361
      ·
        by_cases split5450297 : f.WF≤5450297
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan72 _ _ _ gapPlan72_q1 f seed (by change 5450234≤f.WF; omega) (by change f.WF≤5450297; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan72 _ _ _ gapPlan72_q2 f seed (by change 5450234≤f.WF; omega) (by change f.WF≤5450297; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan73 _ _ _ gapPlan73_q1 f seed (by change 5450298≤f.WF; omega) (by change f.WF≤5450361; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan73 _ _ _ gapPlan73_q2 f seed (by change 5450298≤f.WF; omega) (by change f.WF≤5450361; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5450425 : f.WF≤5450425
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan74 _ _ _ gapPlan74_q1 f seed (by change 5450362≤f.WF; omega) (by change f.WF≤5450425; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan74 _ _ _ gapPlan74_q2 f seed (by change 5450362≤f.WF; omega) (by change f.WF≤5450425; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan75 _ _ _ gapPlan75_q1 f seed (by change 5450426≤f.WF; omega) (by change f.WF≤5450489; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan75 _ _ _ gapPlan75_q2 f seed (by change 5450426≤f.WF; omega) (by change f.WF≤5450489; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5450617 : f.WF≤5450617
      ·
        by_cases split5450553 : f.WF≤5450553
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan76 _ _ _ gapPlan76_q1 f seed (by change 5450490≤f.WF; omega) (by change f.WF≤5450553; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan76 _ _ _ gapPlan76_q2 f seed (by change 5450490≤f.WF; omega) (by change f.WF≤5450553; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan77 _ _ _ gapPlan77_q1 f seed (by change 5450554≤f.WF; omega) (by change f.WF≤5450617; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan77 _ _ _ gapPlan77_q2 f seed (by change 5450554≤f.WF; omega) (by change f.WF≤5450617; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5450681 : f.WF≤5450681
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan78 _ _ _ gapPlan78_q1 f seed (by change 5450618≤f.WF; omega) (by change f.WF≤5450681; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan78 _ _ _ gapPlan78_q2 f seed (by change 5450618≤f.WF; omega) (by change f.WF≤5450681; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan79 _ _ _ gapPlan79_q1 f seed (by change 5450682≤f.WF; omega) (by change f.WF≤5450745; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan79 _ _ _ gapPlan79_q2 f seed (by change 5450682≤f.WF; omega) (by change f.WF≤5450745; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand1R0S04Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5449210 ≤ f.WF) (high : f.WF ≤ 5450745)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5450233 : f.WF≤5450233
  ·
    by_cases split5449721 : f.WF≤5449721
    ·
      by_cases split5449465 : f.WF≤5449465
      ·
        by_cases split5449337 : f.WF≤5449337
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan64 _ _ gapPlan64_q1 (by decide) f lift seed (by change 5449210≤f.WF; omega) (by change f.WF≤5449337; omega) ncap S Az deg onF many agree forced gap).trans gapPlan64_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan65 _ _ gapPlan65_q1 (by decide) f lift seed (by change 5449338≤f.WF; omega) (by change f.WF≤5449465; omega) ncap S Az deg onF many agree forced gap).trans gapPlan65_deg
      ·
        by_cases split5449593 : f.WF≤5449593
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan66 _ _ gapPlan66_q1 (by decide) f lift seed (by change 5449466≤f.WF; omega) (by change f.WF≤5449593; omega) ncap S Az deg onF many agree forced gap).trans gapPlan66_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan67 _ _ gapPlan67_q1 (by decide) f lift seed (by change 5449594≤f.WF; omega) (by change f.WF≤5449721; omega) ncap S Az deg onF many agree forced gap).trans gapPlan67_deg
    ·
      by_cases split5449977 : f.WF≤5449977
      ·
        by_cases split5449849 : f.WF≤5449849
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan68 _ _ gapPlan68_q1 (by decide) f lift seed (by change 5449722≤f.WF; omega) (by change f.WF≤5449849; omega) ncap S Az deg onF many agree forced gap).trans gapPlan68_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan69 _ _ gapPlan69_q1 (by decide) f lift seed (by change 5449850≤f.WF; omega) (by change f.WF≤5449977; omega) ncap S Az deg onF many agree forced gap).trans gapPlan69_deg
      ·
        by_cases split5450105 : f.WF≤5450105
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan70 _ _ gapPlan70_q1 (by decide) f lift seed (by change 5449978≤f.WF; omega) (by change f.WF≤5450105; omega) ncap S Az deg onF many agree forced gap).trans gapPlan70_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan71 _ _ gapPlan71_q1 (by decide) f lift seed (by change 5450106≤f.WF; omega) (by change f.WF≤5450233; omega) ncap S Az deg onF many agree forced gap).trans gapPlan71_deg
  ·
    by_cases split5450489 : f.WF≤5450489
    ·
      by_cases split5450361 : f.WF≤5450361
      ·
        by_cases split5450297 : f.WF≤5450297
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan72 _ _ gapPlan72_q1 (by decide) f lift seed (by change 5450234≤f.WF; omega) (by change f.WF≤5450297; omega) ncap S Az deg onF many agree forced gap).trans gapPlan72_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan73 _ _ gapPlan73_q1 (by decide) f lift seed (by change 5450298≤f.WF; omega) (by change f.WF≤5450361; omega) ncap S Az deg onF many agree forced gap).trans gapPlan73_deg
      ·
        by_cases split5450425 : f.WF≤5450425
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan74 _ _ gapPlan74_q1 (by decide) f lift seed (by change 5450362≤f.WF; omega) (by change f.WF≤5450425; omega) ncap S Az deg onF many agree forced gap).trans gapPlan74_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan75 _ _ gapPlan75_q1 (by decide) f lift seed (by change 5450426≤f.WF; omega) (by change f.WF≤5450489; omega) ncap S Az deg onF many agree forced gap).trans gapPlan75_deg
    ·
      by_cases split5450617 : f.WF≤5450617
      ·
        by_cases split5450553 : f.WF≤5450553
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan76 _ _ gapPlan76_q1 (by decide) f lift seed (by change 5450490≤f.WF; omega) (by change f.WF≤5450553; omega) ncap S Az deg onF many agree forced gap).trans gapPlan76_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan77 _ _ gapPlan77_q1 (by decide) f lift seed (by change 5450554≤f.WF; omega) (by change f.WF≤5450617; omega) ncap S Az deg onF many agree forced gap).trans gapPlan77_deg
      ·
        by_cases split5450681 : f.WF≤5450681
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan78 _ _ gapPlan78_q1 (by decide) f lift seed (by change 5450618≤f.WF; omega) (by change f.WF≤5450681; omega) ncap S Az deg onF many agree forced gap).trans gapPlan78_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan79 _ _ gapPlan79_q1 (by decide) f lift seed (by change 5450682≤f.WF; omega) (by change f.WF≤5450745; omega) ncap S Az deg onF many agree forced gap).trans gapPlan79_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
