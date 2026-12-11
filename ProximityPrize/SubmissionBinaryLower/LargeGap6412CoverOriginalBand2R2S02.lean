import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank13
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
theorem OriginalBand2R2S02Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5698554≤f.WF) (high : f.WF≤5829625)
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
  by_cases split5764089 : f.WF≤5764089
  ·
    by_cases split5731321 : f.WF≤5731321
    ·
      by_cases split5714937 : f.WF≤5714937
      ·
        by_cases split5706745 : f.WF≤5706745
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan272 _ _ _ gapPlan272_q1 f seed (by change 5698554≤f.WF; omega) (by change f.WF≤5706745; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan272 _ _ _ gapPlan272_q2 f seed (by change 5698554≤f.WF; omega) (by change f.WF≤5706745; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan273 _ _ _ gapPlan273_q1 f seed (by change 5706746≤f.WF; omega) (by change f.WF≤5714937; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan273 _ _ _ gapPlan273_q2 f seed (by change 5706746≤f.WF; omega) (by change f.WF≤5714937; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5723129 : f.WF≤5723129
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan274 _ _ _ gapPlan274_q1 f seed (by change 5714938≤f.WF; omega) (by change f.WF≤5723129; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan274 _ _ _ gapPlan274_q2 f seed (by change 5714938≤f.WF; omega) (by change f.WF≤5723129; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan275 _ _ _ gapPlan275_q1 f seed (by change 5723130≤f.WF; omega) (by change f.WF≤5731321; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan275 _ _ _ gapPlan275_q2 f seed (by change 5723130≤f.WF; omega) (by change f.WF≤5731321; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5747705 : f.WF≤5747705
      ·
        by_cases split5739513 : f.WF≤5739513
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan276 _ _ _ gapPlan276_q1 f seed (by change 5731322≤f.WF; omega) (by change f.WF≤5739513; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan276 _ _ _ gapPlan276_q2 f seed (by change 5731322≤f.WF; omega) (by change f.WF≤5739513; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan277 _ _ _ gapPlan277_q1 f seed (by change 5739514≤f.WF; omega) (by change f.WF≤5747705; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan277 _ _ _ gapPlan277_q2 f seed (by change 5739514≤f.WF; omega) (by change f.WF≤5747705; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5755897 : f.WF≤5755897
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan278 _ _ _ gapPlan278_q1 f seed (by change 5747706≤f.WF; omega) (by change f.WF≤5755897; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan278 _ _ _ gapPlan278_q2 f seed (by change 5747706≤f.WF; omega) (by change f.WF≤5755897; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan279 _ _ _ gapPlan279_q1 f seed (by change 5755898≤f.WF; omega) (by change f.WF≤5764089; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan279 _ _ _ gapPlan279_q2 f seed (by change 5755898≤f.WF; omega) (by change f.WF≤5764089; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5796857 : f.WF≤5796857
    ·
      by_cases split5780473 : f.WF≤5780473
      ·
        by_cases split5772281 : f.WF≤5772281
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan280 _ _ _ gapPlan280_q1 f seed (by change 5764090≤f.WF; omega) (by change f.WF≤5772281; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan280 _ _ _ gapPlan280_q2 f seed (by change 5764090≤f.WF; omega) (by change f.WF≤5772281; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan281 _ _ _ gapPlan281_q1 f seed (by change 5772282≤f.WF; omega) (by change f.WF≤5780473; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan281 _ _ _ gapPlan281_q2 f seed (by change 5772282≤f.WF; omega) (by change f.WF≤5780473; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5788665 : f.WF≤5788665
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan282 _ _ _ gapPlan282_q1 f seed (by change 5780474≤f.WF; omega) (by change f.WF≤5788665; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan282 _ _ _ gapPlan282_q2 f seed (by change 5780474≤f.WF; omega) (by change f.WF≤5788665; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan283 _ _ _ gapPlan283_q1 f seed (by change 5788666≤f.WF; omega) (by change f.WF≤5796857; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan283 _ _ _ gapPlan283_q2 f seed (by change 5788666≤f.WF; omega) (by change f.WF≤5796857; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5813241 : f.WF≤5813241
      ·
        by_cases split5805049 : f.WF≤5805049
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan284 _ _ _ gapPlan284_q1 f seed (by change 5796858≤f.WF; omega) (by change f.WF≤5805049; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan284 _ _ _ gapPlan284_q2 f seed (by change 5796858≤f.WF; omega) (by change f.WF≤5805049; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan285 _ _ _ gapPlan285_q1 f seed (by change 5805050≤f.WF; omega) (by change f.WF≤5813241; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan285 _ _ _ gapPlan285_q2 f seed (by change 5805050≤f.WF; omega) (by change f.WF≤5813241; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5821433 : f.WF≤5821433
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan286 _ _ _ gapPlan286_q1 f seed (by change 5813242≤f.WF; omega) (by change f.WF≤5821433; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan286 _ _ _ gapPlan286_q2 f seed (by change 5813242≤f.WF; omega) (by change f.WF≤5821433; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan287 _ _ _ gapPlan287_q1 f seed (by change 5821434≤f.WF; omega) (by change f.WF≤5829625; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan287 _ _ _ gapPlan287_q2 f seed (by change 5821434≤f.WF; omega) (by change f.WF≤5829625; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R2S02Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5698554 ≤ f.WF) (high : f.WF ≤ 5829625)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5764089 : f.WF≤5764089
  ·
    by_cases split5731321 : f.WF≤5731321
    ·
      by_cases split5714937 : f.WF≤5714937
      ·
        by_cases split5706745 : f.WF≤5706745
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan272 _ _ gapPlan272_q1 (by decide) f lift seed (by change 5698554≤f.WF; omega) (by change f.WF≤5706745; omega) ncap S Az deg onF many agree forced gap).trans gapPlan272_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan273 _ _ gapPlan273_q1 (by decide) f lift seed (by change 5706746≤f.WF; omega) (by change f.WF≤5714937; omega) ncap S Az deg onF many agree forced gap).trans gapPlan273_deg
      ·
        by_cases split5723129 : f.WF≤5723129
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan274 _ _ gapPlan274_q1 (by decide) f lift seed (by change 5714938≤f.WF; omega) (by change f.WF≤5723129; omega) ncap S Az deg onF many agree forced gap).trans gapPlan274_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan275 _ _ gapPlan275_q1 (by decide) f lift seed (by change 5723130≤f.WF; omega) (by change f.WF≤5731321; omega) ncap S Az deg onF many agree forced gap).trans gapPlan275_deg
    ·
      by_cases split5747705 : f.WF≤5747705
      ·
        by_cases split5739513 : f.WF≤5739513
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan276 _ _ gapPlan276_q1 (by decide) f lift seed (by change 5731322≤f.WF; omega) (by change f.WF≤5739513; omega) ncap S Az deg onF many agree forced gap).trans gapPlan276_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan277 _ _ gapPlan277_q1 (by decide) f lift seed (by change 5739514≤f.WF; omega) (by change f.WF≤5747705; omega) ncap S Az deg onF many agree forced gap).trans gapPlan277_deg
      ·
        by_cases split5755897 : f.WF≤5755897
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan278 _ _ gapPlan278_q1 (by decide) f lift seed (by change 5747706≤f.WF; omega) (by change f.WF≤5755897; omega) ncap S Az deg onF many agree forced gap).trans gapPlan278_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan279 _ _ gapPlan279_q1 (by decide) f lift seed (by change 5755898≤f.WF; omega) (by change f.WF≤5764089; omega) ncap S Az deg onF many agree forced gap).trans gapPlan279_deg
  ·
    by_cases split5796857 : f.WF≤5796857
    ·
      by_cases split5780473 : f.WF≤5780473
      ·
        by_cases split5772281 : f.WF≤5772281
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan280 _ _ gapPlan280_q1 (by decide) f lift seed (by change 5764090≤f.WF; omega) (by change f.WF≤5772281; omega) ncap S Az deg onF many agree forced gap).trans gapPlan280_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan281 _ _ gapPlan281_q1 (by decide) f lift seed (by change 5772282≤f.WF; omega) (by change f.WF≤5780473; omega) ncap S Az deg onF many agree forced gap).trans gapPlan281_deg
      ·
        by_cases split5788665 : f.WF≤5788665
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan282 _ _ gapPlan282_q1 (by decide) f lift seed (by change 5780474≤f.WF; omega) (by change f.WF≤5788665; omega) ncap S Az deg onF many agree forced gap).trans gapPlan282_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan283 _ _ gapPlan283_q1 (by decide) f lift seed (by change 5788666≤f.WF; omega) (by change f.WF≤5796857; omega) ncap S Az deg onF many agree forced gap).trans gapPlan283_deg
    ·
      by_cases split5813241 : f.WF≤5813241
      ·
        by_cases split5805049 : f.WF≤5805049
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan284 _ _ gapPlan284_q1 (by decide) f lift seed (by change 5796858≤f.WF; omega) (by change f.WF≤5805049; omega) ncap S Az deg onF many agree forced gap).trans gapPlan284_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan285 _ _ gapPlan285_q1 (by decide) f lift seed (by change 5805050≤f.WF; omega) (by change f.WF≤5813241; omega) ncap S Az deg onF many agree forced gap).trans gapPlan285_deg
      ·
        by_cases split5821433 : f.WF≤5821433
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan286 _ _ gapPlan286_q1 (by decide) f lift seed (by change 5813242≤f.WF; omega) (by change f.WF≤5821433; omega) ncap S Az deg onF many agree forced gap).trans gapPlan286_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan287 _ _ gapPlan287_q1 (by decide) f lift seed (by change 5821434≤f.WF; omega) (by change f.WF≤5829625; omega) ncap S Az deg onF many agree forced gap).trans gapPlan287_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
