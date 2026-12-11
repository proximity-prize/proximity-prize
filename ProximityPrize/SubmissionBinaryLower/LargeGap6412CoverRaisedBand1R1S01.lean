import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank15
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
theorem RaisedBand1R1S01Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5453562≤f.WF) (high : f.WF≤5454042)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481948≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,21272≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤199999000000000000*q := by
  by_cases split5453817 : f.WF≤5453817
  ·
    by_cases split5453689 : f.WF≤5453689
    ·
      by_cases split5453625 : f.WF≤5453625
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan310 _ _ _ gapPlan310_q1 f seed (by change 5453562≤f.WF; omega) (by change f.WF≤5453625; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan310 _ _ _ gapPlan310_q2 f seed (by change 5453562≤f.WF; omega) (by change f.WF≤5453625; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan311 _ _ _ gapPlan311_q1 f seed (by change 5453626≤f.WF; omega) (by change f.WF≤5453689; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan311 _ _ _ gapPlan311_q2 f seed (by change 5453626≤f.WF; omega) (by change f.WF≤5453689; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5453753 : f.WF≤5453753
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan312 _ _ _ gapPlan312_q1 f seed (by change 5453690≤f.WF; omega) (by change f.WF≤5453753; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan312 _ _ _ gapPlan312_q2 f seed (by change 5453690≤f.WF; omega) (by change f.WF≤5453753; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan313 _ _ _ gapPlan313_q1 f seed (by change 5453754≤f.WF; omega) (by change f.WF≤5453817; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan313 _ _ _ gapPlan313_q2 f seed (by change 5453754≤f.WF; omega) (by change f.WF≤5453817; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5453930 : f.WF≤5453930
    ·
      by_cases split5453874 : f.WF≤5453874
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan314 _ _ _ gapPlan314_q1 f seed (by change 5453818≤f.WF; omega) (by change f.WF≤5453874; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan314 _ _ _ gapPlan314_q2 f seed (by change 5453818≤f.WF; omega) (by change f.WF≤5453874; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan315 _ _ _ gapPlan315_q1 f seed (by change 5453875≤f.WF; omega) (by change f.WF≤5453930; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan315 _ _ _ gapPlan315_q2 f seed (by change 5453875≤f.WF; omega) (by change f.WF≤5453930; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5453986 : f.WF≤5453986
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan316 _ _ _ gapPlan316_q1 f seed (by change 5453931≤f.WF; omega) (by change f.WF≤5453986; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan316 _ _ _ gapPlan316_q2 f seed (by change 5453931≤f.WF; omega) (by change f.WF≤5453986; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan317 _ _ _ gapPlan317_q1 f seed (by change 5453987≤f.WF; omega) (by change f.WF≤5454042; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan317 _ _ _ gapPlan317_q2 f seed (by change 5453987≤f.WF; omega) (by change f.WF≤5454042; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem RaisedBand1R1S01Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5453562 ≤ f.WF) (high : f.WF ≤ 5454042)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 21272 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5453817 : f.WF≤5453817
  ·
    by_cases split5453689 : f.WF≤5453689
    ·
      by_cases split5453625 : f.WF≤5453625
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan310 _ _ gapPlan310_q1 (by decide) f lift seed (by change 5453562≤f.WF; omega) (by change f.WF≤5453625; omega) ncap S Az deg onF many agree forced gap).trans gapPlan310_deg
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan311 _ _ gapPlan311_q1 (by decide) f lift seed (by change 5453626≤f.WF; omega) (by change f.WF≤5453689; omega) ncap S Az deg onF many agree forced gap).trans gapPlan311_deg
    ·
      by_cases split5453753 : f.WF≤5453753
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan312 _ _ gapPlan312_q1 (by decide) f lift seed (by change 5453690≤f.WF; omega) (by change f.WF≤5453753; omega) ncap S Az deg onF many agree forced gap).trans gapPlan312_deg
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan313 _ _ gapPlan313_q1 (by decide) f lift seed (by change 5453754≤f.WF; omega) (by change f.WF≤5453817; omega) ncap S Az deg onF many agree forced gap).trans gapPlan313_deg
  ·
    by_cases split5453930 : f.WF≤5453930
    ·
      by_cases split5453874 : f.WF≤5453874
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan314 _ _ gapPlan314_q1 (by decide) f lift seed (by change 5453818≤f.WF; omega) (by change f.WF≤5453874; omega) ncap S Az deg onF many agree forced gap).trans gapPlan314_deg
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan315 _ _ gapPlan315_q1 (by decide) f lift seed (by change 5453875≤f.WF; omega) (by change f.WF≤5453930; omega) ncap S Az deg onF many agree forced gap).trans gapPlan315_deg
    ·
      by_cases split5453986 : f.WF≤5453986
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan316 _ _ gapPlan316_q1 (by decide) f lift seed (by change 5453931≤f.WF; omega) (by change f.WF≤5453986; omega) ncap S Az deg onF many agree forced gap).trans gapPlan316_deg
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan317 _ _ gapPlan317_q1 (by decide) f lift seed (by change 5453987≤f.WF; omega) (by change f.WF≤5454042; omega) ncap S Az deg onF many agree forced gap).trans gapPlan317_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
