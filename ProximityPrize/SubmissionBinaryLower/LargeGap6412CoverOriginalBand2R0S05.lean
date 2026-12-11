import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank09
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank10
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
theorem OriginalBand2R0S05Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5514362≤f.WF) (high : f.WF≤5515961)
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
  by_cases split5515385 : f.WF≤5515385
  ·
    by_cases split5514873 : f.WF≤5514873
    ·
      by_cases split5514617 : f.WF≤5514617
      ·
        by_cases split5514489 : f.WF≤5514489
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan189 _ _ _ gapPlan189_q1 f seed (by change 5514362≤f.WF; omega) (by change f.WF≤5514489; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan189 _ _ _ gapPlan189_q2 f seed (by change 5514362≤f.WF; omega) (by change f.WF≤5514489; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan190 _ _ _ gapPlan190_q1 f seed (by change 5514490≤f.WF; omega) (by change f.WF≤5514617; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan190 _ _ _ gapPlan190_q2 f seed (by change 5514490≤f.WF; omega) (by change f.WF≤5514617; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5514745 : f.WF≤5514745
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan191 _ _ _ gapPlan191_q1 f seed (by change 5514618≤f.WF; omega) (by change f.WF≤5514745; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan191 _ _ _ gapPlan191_q2 f seed (by change 5514618≤f.WF; omega) (by change f.WF≤5514745; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan192 _ _ _ gapPlan192_q1 f seed (by change 5514746≤f.WF; omega) (by change f.WF≤5514873; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan192 _ _ _ gapPlan192_q2 f seed (by change 5514746≤f.WF; omega) (by change f.WF≤5514873; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5515129 : f.WF≤5515129
      ·
        by_cases split5515001 : f.WF≤5515001
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan193 _ _ _ gapPlan193_q1 f seed (by change 5514874≤f.WF; omega) (by change f.WF≤5515001; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan193 _ _ _ gapPlan193_q2 f seed (by change 5514874≤f.WF; omega) (by change f.WF≤5515001; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan194 _ _ _ gapPlan194_q1 f seed (by change 5515002≤f.WF; omega) (by change f.WF≤5515129; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan194 _ _ _ gapPlan194_q2 f seed (by change 5515002≤f.WF; omega) (by change f.WF≤5515129; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5515257 : f.WF≤5515257
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan195 _ _ _ gapPlan195_q1 f seed (by change 5515130≤f.WF; omega) (by change f.WF≤5515257; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan195 _ _ _ gapPlan195_q2 f seed (by change 5515130≤f.WF; omega) (by change f.WF≤5515257; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan196 _ _ _ gapPlan196_q1 f seed (by change 5515258≤f.WF; omega) (by change f.WF≤5515385; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan196 _ _ _ gapPlan196_q2 f seed (by change 5515258≤f.WF; omega) (by change f.WF≤5515385; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5515705 : f.WF≤5515705
    ·
      by_cases split5515577 : f.WF≤5515577
      ·
        by_cases split5515513 : f.WF≤5515513
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan197 _ _ _ gapPlan197_q1 f seed (by change 5515386≤f.WF; omega) (by change f.WF≤5515513; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan197 _ _ _ gapPlan197_q2 f seed (by change 5515386≤f.WF; omega) (by change f.WF≤5515513; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan198 _ _ _ gapPlan198_q1 f seed (by change 5515514≤f.WF; omega) (by change f.WF≤5515577; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan198 _ _ _ gapPlan198_q2 f seed (by change 5515514≤f.WF; omega) (by change f.WF≤5515577; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5515641 : f.WF≤5515641
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan199 _ _ _ gapPlan199_q1 f seed (by change 5515578≤f.WF; omega) (by change f.WF≤5515641; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan199 _ _ _ gapPlan199_q2 f seed (by change 5515578≤f.WF; omega) (by change f.WF≤5515641; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan200 _ _ _ gapPlan200_q1 f seed (by change 5515642≤f.WF; omega) (by change f.WF≤5515705; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan200 _ _ _ gapPlan200_q2 f seed (by change 5515642≤f.WF; omega) (by change f.WF≤5515705; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5515833 : f.WF≤5515833
      ·
        by_cases split5515769 : f.WF≤5515769
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan201 _ _ _ gapPlan201_q1 f seed (by change 5515706≤f.WF; omega) (by change f.WF≤5515769; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan201 _ _ _ gapPlan201_q2 f seed (by change 5515706≤f.WF; omega) (by change f.WF≤5515769; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan202 _ _ _ gapPlan202_q1 f seed (by change 5515770≤f.WF; omega) (by change f.WF≤5515833; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan202 _ _ _ gapPlan202_q2 f seed (by change 5515770≤f.WF; omega) (by change f.WF≤5515833; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5515897 : f.WF≤5515897
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan203 _ _ _ gapPlan203_q1 f seed (by change 5515834≤f.WF; omega) (by change f.WF≤5515897; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan203 _ _ _ gapPlan203_q2 f seed (by change 5515834≤f.WF; omega) (by change f.WF≤5515897; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan204 _ _ _ gapPlan204_q1 f seed (by change 5515898≤f.WF; omega) (by change f.WF≤5515961; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan204 _ _ _ gapPlan204_q2 f seed (by change 5515898≤f.WF; omega) (by change f.WF≤5515961; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R0S05Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5514362 ≤ f.WF) (high : f.WF ≤ 5515961)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5515385 : f.WF≤5515385
  ·
    by_cases split5514873 : f.WF≤5514873
    ·
      by_cases split5514617 : f.WF≤5514617
      ·
        by_cases split5514489 : f.WF≤5514489
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan189 _ _ gapPlan189_q1 (by decide) f lift seed (by change 5514362≤f.WF; omega) (by change f.WF≤5514489; omega) ncap S Az deg onF many agree forced gap).trans gapPlan189_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan190 _ _ gapPlan190_q1 (by decide) f lift seed (by change 5514490≤f.WF; omega) (by change f.WF≤5514617; omega) ncap S Az deg onF many agree forced gap).trans gapPlan190_deg
      ·
        by_cases split5514745 : f.WF≤5514745
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan191 _ _ gapPlan191_q1 (by decide) f lift seed (by change 5514618≤f.WF; omega) (by change f.WF≤5514745; omega) ncap S Az deg onF many agree forced gap).trans gapPlan191_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan192 _ _ gapPlan192_q1 (by decide) f lift seed (by change 5514746≤f.WF; omega) (by change f.WF≤5514873; omega) ncap S Az deg onF many agree forced gap).trans gapPlan192_deg
    ·
      by_cases split5515129 : f.WF≤5515129
      ·
        by_cases split5515001 : f.WF≤5515001
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan193 _ _ gapPlan193_q1 (by decide) f lift seed (by change 5514874≤f.WF; omega) (by change f.WF≤5515001; omega) ncap S Az deg onF many agree forced gap).trans gapPlan193_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan194 _ _ gapPlan194_q1 (by decide) f lift seed (by change 5515002≤f.WF; omega) (by change f.WF≤5515129; omega) ncap S Az deg onF many agree forced gap).trans gapPlan194_deg
      ·
        by_cases split5515257 : f.WF≤5515257
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan195 _ _ gapPlan195_q1 (by decide) f lift seed (by change 5515130≤f.WF; omega) (by change f.WF≤5515257; omega) ncap S Az deg onF many agree forced gap).trans gapPlan195_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan196 _ _ gapPlan196_q1 (by decide) f lift seed (by change 5515258≤f.WF; omega) (by change f.WF≤5515385; omega) ncap S Az deg onF many agree forced gap).trans gapPlan196_deg
  ·
    by_cases split5515705 : f.WF≤5515705
    ·
      by_cases split5515577 : f.WF≤5515577
      ·
        by_cases split5515513 : f.WF≤5515513
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan197 _ _ gapPlan197_q1 (by decide) f lift seed (by change 5515386≤f.WF; omega) (by change f.WF≤5515513; omega) ncap S Az deg onF many agree forced gap).trans gapPlan197_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan198 _ _ gapPlan198_q1 (by decide) f lift seed (by change 5515514≤f.WF; omega) (by change f.WF≤5515577; omega) ncap S Az deg onF many agree forced gap).trans gapPlan198_deg
      ·
        by_cases split5515641 : f.WF≤5515641
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan199 _ _ gapPlan199_q1 (by decide) f lift seed (by change 5515578≤f.WF; omega) (by change f.WF≤5515641; omega) ncap S Az deg onF many agree forced gap).trans gapPlan199_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan200 _ _ gapPlan200_q1 (by decide) f lift seed (by change 5515642≤f.WF; omega) (by change f.WF≤5515705; omega) ncap S Az deg onF many agree forced gap).trans gapPlan200_deg
    ·
      by_cases split5515833 : f.WF≤5515833
      ·
        by_cases split5515769 : f.WF≤5515769
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan201 _ _ gapPlan201_q1 (by decide) f lift seed (by change 5515706≤f.WF; omega) (by change f.WF≤5515769; omega) ncap S Az deg onF many agree forced gap).trans gapPlan201_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan202 _ _ gapPlan202_q1 (by decide) f lift seed (by change 5515770≤f.WF; omega) (by change f.WF≤5515833; omega) ncap S Az deg onF many agree forced gap).trans gapPlan202_deg
      ·
        by_cases split5515897 : f.WF≤5515897
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan203 _ _ gapPlan203_q1 (by decide) f lift seed (by change 5515834≤f.WF; omega) (by change f.WF≤5515897; omega) ncap S Az deg onF many agree forced gap).trans gapPlan203_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan204 _ _ gapPlan204_q1 (by decide) f lift seed (by change 5515898≤f.WF; omega) (by change f.WF≤5515961; omega) ncap S Az deg onF many agree forced gap).trans gapPlan204_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
