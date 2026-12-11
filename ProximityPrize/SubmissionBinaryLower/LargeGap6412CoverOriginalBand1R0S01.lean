import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank00
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank01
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
theorem OriginalBand1R0S01Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5369850≤f.WF) (high : f.WF≤5425145)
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
  by_cases split5402617 : f.WF≤5402617
  ·
    by_cases split5386233 : f.WF≤5386233
    ·
      by_cases split5378041 : f.WF≤5378041
      ·
        by_cases split5373945 : f.WF≤5373945
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan16 _ _ _ gapPlan16_q1 f seed (by change 5369850≤f.WF; omega) (by change f.WF≤5373945; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan16 _ _ _ gapPlan16_q2 f seed (by change 5369850≤f.WF; omega) (by change f.WF≤5373945; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan17 _ _ _ gapPlan17_q1 f seed (by change 5373946≤f.WF; omega) (by change f.WF≤5378041; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan17 _ _ _ gapPlan17_q2 f seed (by change 5373946≤f.WF; omega) (by change f.WF≤5378041; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5382137 : f.WF≤5382137
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan18 _ _ _ gapPlan18_q1 f seed (by change 5378042≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan18 _ _ _ gapPlan18_q2 f seed (by change 5378042≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan19 _ _ _ gapPlan19_q1 f seed (by change 5382138≤f.WF; omega) (by change f.WF≤5386233; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan19 _ _ _ gapPlan19_q2 f seed (by change 5382138≤f.WF; omega) (by change f.WF≤5386233; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5394425 : f.WF≤5394425
      ·
        by_cases split5390329 : f.WF≤5390329
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan20 _ _ _ gapPlan20_q1 f seed (by change 5386234≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan20 _ _ _ gapPlan20_q2 f seed (by change 5386234≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan21 _ _ _ gapPlan21_q1 f seed (by change 5390330≤f.WF; omega) (by change f.WF≤5394425; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan21 _ _ _ gapPlan21_q2 f seed (by change 5390330≤f.WF; omega) (by change f.WF≤5394425; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5398521 : f.WF≤5398521
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan22 _ _ _ gapPlan22_q1 f seed (by change 5394426≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan22 _ _ _ gapPlan22_q2 f seed (by change 5394426≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan23 _ _ _ gapPlan23_q1 f seed (by change 5398522≤f.WF; omega) (by change f.WF≤5402617; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan23 _ _ _ gapPlan23_q2 f seed (by change 5398522≤f.WF; omega) (by change f.WF≤5402617; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5416953 : f.WF≤5416953
    ·
      by_cases split5410809 : f.WF≤5410809
      ·
        by_cases split5406713 : f.WF≤5406713
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan24 _ _ _ gapPlan24_q1 f seed (by change 5402618≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan24 _ _ _ gapPlan24_q2 f seed (by change 5402618≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan25 _ _ _ gapPlan25_q1 f seed (by change 5406714≤f.WF; omega) (by change f.WF≤5410809; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan25 _ _ _ gapPlan25_q2 f seed (by change 5406714≤f.WF; omega) (by change f.WF≤5410809; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5414905 : f.WF≤5414905
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan26 _ _ _ gapPlan26_q1 f seed (by change 5410810≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan26 _ _ _ gapPlan26_q2 f seed (by change 5410810≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan27 _ _ _ gapPlan27_q1 f seed (by change 5414906≤f.WF; omega) (by change f.WF≤5416953; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan27 _ _ _ gapPlan27_q2 f seed (by change 5414906≤f.WF; omega) (by change f.WF≤5416953; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5421049 : f.WF≤5421049
      ·
        by_cases split5419001 : f.WF≤5419001
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan28 _ _ _ gapPlan28_q1 f seed (by change 5416954≤f.WF; omega) (by change f.WF≤5419001; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan28 _ _ _ gapPlan28_q2 f seed (by change 5416954≤f.WF; omega) (by change f.WF≤5419001; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan29 _ _ _ gapPlan29_q1 f seed (by change 5419002≤f.WF; omega) (by change f.WF≤5421049; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan29 _ _ _ gapPlan29_q2 f seed (by change 5419002≤f.WF; omega) (by change f.WF≤5421049; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5423097 : f.WF≤5423097
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan30 _ _ _ gapPlan30_q1 f seed (by change 5421050≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan30 _ _ _ gapPlan30_q2 f seed (by change 5421050≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan31 _ _ _ gapPlan31_q1 f seed (by change 5423098≤f.WF; omega) (by change f.WF≤5425145; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan31 _ _ _ gapPlan31_q2 f seed (by change 5423098≤f.WF; omega) (by change f.WF≤5425145; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand1R0S01Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5369850 ≤ f.WF) (high : f.WF ≤ 5425145)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5402617 : f.WF≤5402617
  ·
    by_cases split5386233 : f.WF≤5386233
    ·
      by_cases split5378041 : f.WF≤5378041
      ·
        by_cases split5373945 : f.WF≤5373945
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan16 _ _ gapPlan16_q1 (by decide) f lift seed (by change 5369850≤f.WF; omega) (by change f.WF≤5373945; omega) ncap S Az deg onF many agree forced gap).trans gapPlan16_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan17 _ _ gapPlan17_q1 (by decide) f lift seed (by change 5373946≤f.WF; omega) (by change f.WF≤5378041; omega) ncap S Az deg onF many agree forced gap).trans gapPlan17_deg
      ·
        by_cases split5382137 : f.WF≤5382137
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan18 _ _ gapPlan18_q1 (by decide) f lift seed (by change 5378042≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S Az deg onF many agree forced gap).trans gapPlan18_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan19 _ _ gapPlan19_q1 (by decide) f lift seed (by change 5382138≤f.WF; omega) (by change f.WF≤5386233; omega) ncap S Az deg onF many agree forced gap).trans gapPlan19_deg
    ·
      by_cases split5394425 : f.WF≤5394425
      ·
        by_cases split5390329 : f.WF≤5390329
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan20 _ _ gapPlan20_q1 (by decide) f lift seed (by change 5386234≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S Az deg onF many agree forced gap).trans gapPlan20_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan21 _ _ gapPlan21_q1 (by decide) f lift seed (by change 5390330≤f.WF; omega) (by change f.WF≤5394425; omega) ncap S Az deg onF many agree forced gap).trans gapPlan21_deg
      ·
        by_cases split5398521 : f.WF≤5398521
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan22 _ _ gapPlan22_q1 (by decide) f lift seed (by change 5394426≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S Az deg onF many agree forced gap).trans gapPlan22_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan23 _ _ gapPlan23_q1 (by decide) f lift seed (by change 5398522≤f.WF; omega) (by change f.WF≤5402617; omega) ncap S Az deg onF many agree forced gap).trans gapPlan23_deg
  ·
    by_cases split5416953 : f.WF≤5416953
    ·
      by_cases split5410809 : f.WF≤5410809
      ·
        by_cases split5406713 : f.WF≤5406713
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan24 _ _ gapPlan24_q1 (by decide) f lift seed (by change 5402618≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S Az deg onF many agree forced gap).trans gapPlan24_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan25 _ _ gapPlan25_q1 (by decide) f lift seed (by change 5406714≤f.WF; omega) (by change f.WF≤5410809; omega) ncap S Az deg onF many agree forced gap).trans gapPlan25_deg
      ·
        by_cases split5414905 : f.WF≤5414905
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan26 _ _ gapPlan26_q1 (by decide) f lift seed (by change 5410810≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S Az deg onF many agree forced gap).trans gapPlan26_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan27 _ _ gapPlan27_q1 (by decide) f lift seed (by change 5414906≤f.WF; omega) (by change f.WF≤5416953; omega) ncap S Az deg onF many agree forced gap).trans gapPlan27_deg
    ·
      by_cases split5421049 : f.WF≤5421049
      ·
        by_cases split5419001 : f.WF≤5419001
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan28 _ _ gapPlan28_q1 (by decide) f lift seed (by change 5416954≤f.WF; omega) (by change f.WF≤5419001; omega) ncap S Az deg onF many agree forced gap).trans gapPlan28_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan29 _ _ gapPlan29_q1 (by decide) f lift seed (by change 5419002≤f.WF; omega) (by change f.WF≤5421049; omega) ncap S Az deg onF many agree forced gap).trans gapPlan29_deg
      ·
        by_cases split5423097 : f.WF≤5423097
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan30 _ _ gapPlan30_q1 (by decide) f lift seed (by change 5421050≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S Az deg onF many agree forced gap).trans gapPlan30_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan31 _ _ gapPlan31_q1 (by decide) f lift seed (by change 5423098≤f.WF; omega) (by change f.WF≤5425145; omega) ncap S Az deg onF many agree forced gap).trans gapPlan31_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
