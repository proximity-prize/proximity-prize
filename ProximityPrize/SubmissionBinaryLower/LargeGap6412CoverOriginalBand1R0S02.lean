import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank01
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank02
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
theorem OriginalBand1R0S02Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5425146≤f.WF) (high : f.WF≤5443577)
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
  by_cases split5437433 : f.WF≤5437433
  ·
    by_cases split5433337 : f.WF≤5433337
    ·
      by_cases split5429241 : f.WF≤5429241
      ·
        by_cases split5427193 : f.WF≤5427193
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan32 _ _ _ gapPlan32_q1 f seed (by change 5425146≤f.WF; omega) (by change f.WF≤5427193; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan32 _ _ _ gapPlan32_q2 f seed (by change 5425146≤f.WF; omega) (by change f.WF≤5427193; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan33 _ _ _ gapPlan33_q1 f seed (by change 5427194≤f.WF; omega) (by change f.WF≤5429241; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan33 _ _ _ gapPlan33_q2 f seed (by change 5427194≤f.WF; omega) (by change f.WF≤5429241; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5431289 : f.WF≤5431289
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan34 _ _ _ gapPlan34_q1 f seed (by change 5429242≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan34 _ _ _ gapPlan34_q2 f seed (by change 5429242≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan35 _ _ _ gapPlan35_q1 f seed (by change 5431290≤f.WF; omega) (by change f.WF≤5433337; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan35 _ _ _ gapPlan35_q2 f seed (by change 5431290≤f.WF; omega) (by change f.WF≤5433337; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5435385 : f.WF≤5435385
      ·
        by_cases split5434361 : f.WF≤5434361
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan36 _ _ _ gapPlan36_q1 f seed (by change 5433338≤f.WF; omega) (by change f.WF≤5434361; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan36 _ _ _ gapPlan36_q2 f seed (by change 5433338≤f.WF; omega) (by change f.WF≤5434361; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan37 _ _ _ gapPlan37_q1 f seed (by change 5434362≤f.WF; omega) (by change f.WF≤5435385; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan37 _ _ _ gapPlan37_q2 f seed (by change 5434362≤f.WF; omega) (by change f.WF≤5435385; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5436409 : f.WF≤5436409
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan38 _ _ _ gapPlan38_q1 f seed (by change 5435386≤f.WF; omega) (by change f.WF≤5436409; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan38 _ _ _ gapPlan38_q2 f seed (by change 5435386≤f.WF; omega) (by change f.WF≤5436409; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan39 _ _ _ gapPlan39_q1 f seed (by change 5436410≤f.WF; omega) (by change f.WF≤5437433; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan39 _ _ _ gapPlan39_q2 f seed (by change 5436410≤f.WF; omega) (by change f.WF≤5437433; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5441529 : f.WF≤5441529
    ·
      by_cases split5439481 : f.WF≤5439481
      ·
        by_cases split5438457 : f.WF≤5438457
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan40 _ _ _ gapPlan40_q1 f seed (by change 5437434≤f.WF; omega) (by change f.WF≤5438457; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan40 _ _ _ gapPlan40_q2 f seed (by change 5437434≤f.WF; omega) (by change f.WF≤5438457; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan41 _ _ _ gapPlan41_q1 f seed (by change 5438458≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan41 _ _ _ gapPlan41_q2 f seed (by change 5438458≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5440505 : f.WF≤5440505
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan42 _ _ _ gapPlan42_q1 f seed (by change 5439482≤f.WF; omega) (by change f.WF≤5440505; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan42 _ _ _ gapPlan42_q2 f seed (by change 5439482≤f.WF; omega) (by change f.WF≤5440505; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan43 _ _ _ gapPlan43_q1 f seed (by change 5440506≤f.WF; omega) (by change f.WF≤5441529; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan43 _ _ _ gapPlan43_q2 f seed (by change 5440506≤f.WF; omega) (by change f.WF≤5441529; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5442553 : f.WF≤5442553
      ·
        by_cases split5442041 : f.WF≤5442041
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan44 _ _ _ gapPlan44_q1 f seed (by change 5441530≤f.WF; omega) (by change f.WF≤5442041; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan44 _ _ _ gapPlan44_q2 f seed (by change 5441530≤f.WF; omega) (by change f.WF≤5442041; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan45 _ _ _ gapPlan45_q1 f seed (by change 5442042≤f.WF; omega) (by change f.WF≤5442553; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan45 _ _ _ gapPlan45_q2 f seed (by change 5442042≤f.WF; omega) (by change f.WF≤5442553; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5443065 : f.WF≤5443065
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan46 _ _ _ gapPlan46_q1 f seed (by change 5442554≤f.WF; omega) (by change f.WF≤5443065; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan46 _ _ _ gapPlan46_q2 f seed (by change 5442554≤f.WF; omega) (by change f.WF≤5443065; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan47 _ _ _ gapPlan47_q1 f seed (by change 5443066≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan47 _ _ _ gapPlan47_q2 f seed (by change 5443066≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand1R0S02Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5425146 ≤ f.WF) (high : f.WF ≤ 5443577)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5437433 : f.WF≤5437433
  ·
    by_cases split5433337 : f.WF≤5433337
    ·
      by_cases split5429241 : f.WF≤5429241
      ·
        by_cases split5427193 : f.WF≤5427193
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan32 _ _ gapPlan32_q1 (by decide) f lift seed (by change 5425146≤f.WF; omega) (by change f.WF≤5427193; omega) ncap S Az deg onF many agree forced gap).trans gapPlan32_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan33 _ _ gapPlan33_q1 (by decide) f lift seed (by change 5427194≤f.WF; omega) (by change f.WF≤5429241; omega) ncap S Az deg onF many agree forced gap).trans gapPlan33_deg
      ·
        by_cases split5431289 : f.WF≤5431289
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan34 _ _ gapPlan34_q1 (by decide) f lift seed (by change 5429242≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S Az deg onF many agree forced gap).trans gapPlan34_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan35 _ _ gapPlan35_q1 (by decide) f lift seed (by change 5431290≤f.WF; omega) (by change f.WF≤5433337; omega) ncap S Az deg onF many agree forced gap).trans gapPlan35_deg
    ·
      by_cases split5435385 : f.WF≤5435385
      ·
        by_cases split5434361 : f.WF≤5434361
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan36 _ _ gapPlan36_q1 (by decide) f lift seed (by change 5433338≤f.WF; omega) (by change f.WF≤5434361; omega) ncap S Az deg onF many agree forced gap).trans gapPlan36_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan37 _ _ gapPlan37_q1 (by decide) f lift seed (by change 5434362≤f.WF; omega) (by change f.WF≤5435385; omega) ncap S Az deg onF many agree forced gap).trans gapPlan37_deg
      ·
        by_cases split5436409 : f.WF≤5436409
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan38 _ _ gapPlan38_q1 (by decide) f lift seed (by change 5435386≤f.WF; omega) (by change f.WF≤5436409; omega) ncap S Az deg onF many agree forced gap).trans gapPlan38_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan39 _ _ gapPlan39_q1 (by decide) f lift seed (by change 5436410≤f.WF; omega) (by change f.WF≤5437433; omega) ncap S Az deg onF many agree forced gap).trans gapPlan39_deg
  ·
    by_cases split5441529 : f.WF≤5441529
    ·
      by_cases split5439481 : f.WF≤5439481
      ·
        by_cases split5438457 : f.WF≤5438457
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan40 _ _ gapPlan40_q1 (by decide) f lift seed (by change 5437434≤f.WF; omega) (by change f.WF≤5438457; omega) ncap S Az deg onF many agree forced gap).trans gapPlan40_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan41 _ _ gapPlan41_q1 (by decide) f lift seed (by change 5438458≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S Az deg onF many agree forced gap).trans gapPlan41_deg
      ·
        by_cases split5440505 : f.WF≤5440505
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan42 _ _ gapPlan42_q1 (by decide) f lift seed (by change 5439482≤f.WF; omega) (by change f.WF≤5440505; omega) ncap S Az deg onF many agree forced gap).trans gapPlan42_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan43 _ _ gapPlan43_q1 (by decide) f lift seed (by change 5440506≤f.WF; omega) (by change f.WF≤5441529; omega) ncap S Az deg onF many agree forced gap).trans gapPlan43_deg
    ·
      by_cases split5442553 : f.WF≤5442553
      ·
        by_cases split5442041 : f.WF≤5442041
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan44 _ _ gapPlan44_q1 (by decide) f lift seed (by change 5441530≤f.WF; omega) (by change f.WF≤5442041; omega) ncap S Az deg onF many agree forced gap).trans gapPlan44_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan45 _ _ gapPlan45_q1 (by decide) f lift seed (by change 5442042≤f.WF; omega) (by change f.WF≤5442553; omega) ncap S Az deg onF many agree forced gap).trans gapPlan45_deg
      ·
        by_cases split5443065 : f.WF≤5443065
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan46 _ _ gapPlan46_q1 (by decide) f lift seed (by change 5442554≤f.WF; omega) (by change f.WF≤5443065; omega) ncap S Az deg onF many agree forced gap).trans gapPlan46_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan47 _ _ gapPlan47_q1 (by decide) f lift seed (by change 5443066≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S Az deg onF many agree forced gap).trans gapPlan47_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
