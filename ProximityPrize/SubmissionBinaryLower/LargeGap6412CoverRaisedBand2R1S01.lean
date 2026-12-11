import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank16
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
theorem RaisedBand2R1S01Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5520506≤f.WF) (high : f.WF≤5522169)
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
  by_cases split5521529 : f.WF≤5521529
  ·
    by_cases split5521017 : f.WF≤5521017
    ·
      by_cases split5520761 : f.WF≤5520761
      ·
        by_cases split5520633 : f.WF≤5520633
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan334 _ _ _ gapPlan334_q1 f seed (by change 5520506≤f.WF; omega) (by change f.WF≤5520633; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan334 _ _ _ gapPlan334_q2 f seed (by change 5520506≤f.WF; omega) (by change f.WF≤5520633; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan335 _ _ _ gapPlan335_q1 f seed (by change 5520634≤f.WF; omega) (by change f.WF≤5520761; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan335 _ _ _ gapPlan335_q2 f seed (by change 5520634≤f.WF; omega) (by change f.WF≤5520761; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5520889 : f.WF≤5520889
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan336 _ _ _ gapPlan336_q1 f seed (by change 5520762≤f.WF; omega) (by change f.WF≤5520889; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan336 _ _ _ gapPlan336_q2 f seed (by change 5520762≤f.WF; omega) (by change f.WF≤5520889; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan337 _ _ _ gapPlan337_q1 f seed (by change 5520890≤f.WF; omega) (by change f.WF≤5521017; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan337 _ _ _ gapPlan337_q2 f seed (by change 5520890≤f.WF; omega) (by change f.WF≤5521017; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5521273 : f.WF≤5521273
      ·
        by_cases split5521145 : f.WF≤5521145
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan338 _ _ _ gapPlan338_q1 f seed (by change 5521018≤f.WF; omega) (by change f.WF≤5521145; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan338 _ _ _ gapPlan338_q2 f seed (by change 5521018≤f.WF; omega) (by change f.WF≤5521145; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan339 _ _ _ gapPlan339_q1 f seed (by change 5521146≤f.WF; omega) (by change f.WF≤5521273; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan339 _ _ _ gapPlan339_q2 f seed (by change 5521146≤f.WF; omega) (by change f.WF≤5521273; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5521401 : f.WF≤5521401
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan340 _ _ _ gapPlan340_q1 f seed (by change 5521274≤f.WF; omega) (by change f.WF≤5521401; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan340 _ _ _ gapPlan340_q2 f seed (by change 5521274≤f.WF; omega) (by change f.WF≤5521401; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan341 _ _ _ gapPlan341_q1 f seed (by change 5521402≤f.WF; omega) (by change f.WF≤5521529; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan341 _ _ _ gapPlan341_q2 f seed (by change 5521402≤f.WF; omega) (by change f.WF≤5521529; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5521785 : f.WF≤5521785
    ·
      by_cases split5521657 : f.WF≤5521657
      ·
        by_cases split5521593 : f.WF≤5521593
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan342 _ _ _ gapPlan342_q1 f seed (by change 5521530≤f.WF; omega) (by change f.WF≤5521593; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan342 _ _ _ gapPlan342_q2 f seed (by change 5521530≤f.WF; omega) (by change f.WF≤5521593; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan343 _ _ _ gapPlan343_q1 f seed (by change 5521594≤f.WF; omega) (by change f.WF≤5521657; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan343 _ _ _ gapPlan343_q2 f seed (by change 5521594≤f.WF; omega) (by change f.WF≤5521657; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5521721 : f.WF≤5521721
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan344 _ _ _ gapPlan344_q1 f seed (by change 5521658≤f.WF; omega) (by change f.WF≤5521721; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan344 _ _ _ gapPlan344_q2 f seed (by change 5521658≤f.WF; omega) (by change f.WF≤5521721; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan345 _ _ _ gapPlan345_q1 f seed (by change 5521722≤f.WF; omega) (by change f.WF≤5521785; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan345 _ _ _ gapPlan345_q2 f seed (by change 5521722≤f.WF; omega) (by change f.WF≤5521785; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5521913 : f.WF≤5521913
      ·
        by_cases split5521849 : f.WF≤5521849
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan346 _ _ _ gapPlan346_q1 f seed (by change 5521786≤f.WF; omega) (by change f.WF≤5521849; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan346 _ _ _ gapPlan346_q2 f seed (by change 5521786≤f.WF; omega) (by change f.WF≤5521849; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan347 _ _ _ gapPlan347_q1 f seed (by change 5521850≤f.WF; omega) (by change f.WF≤5521913; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan347 _ _ _ gapPlan347_q2 f seed (by change 5521850≤f.WF; omega) (by change f.WF≤5521913; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5522041 : f.WF≤5522041
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan348 _ _ _ gapPlan348_q1 f seed (by change 5521914≤f.WF; omega) (by change f.WF≤5522041; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan348 _ _ _ gapPlan348_q2 f seed (by change 5521914≤f.WF; omega) (by change f.WF≤5522041; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan349 _ _ _ gapPlan349_q1 f seed (by change 5522042≤f.WF; omega) (by change f.WF≤5522169; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan349 _ _ _ gapPlan349_q2 f seed (by change 5522042≤f.WF; omega) (by change f.WF≤5522169; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem RaisedBand2R1S01Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5520506 ≤ f.WF) (high : f.WF ≤ 5522169)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27500 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5521529 : f.WF≤5521529
  ·
    by_cases split5521017 : f.WF≤5521017
    ·
      by_cases split5520761 : f.WF≤5520761
      ·
        by_cases split5520633 : f.WF≤5520633
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan334 _ _ gapPlan334_q1 (by decide) f lift seed (by change 5520506≤f.WF; omega) (by change f.WF≤5520633; omega) ncap S Az deg onF many agree forced gap).trans gapPlan334_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan335 _ _ gapPlan335_q1 (by decide) f lift seed (by change 5520634≤f.WF; omega) (by change f.WF≤5520761; omega) ncap S Az deg onF many agree forced gap).trans gapPlan335_deg
      ·
        by_cases split5520889 : f.WF≤5520889
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan336 _ _ gapPlan336_q1 (by decide) f lift seed (by change 5520762≤f.WF; omega) (by change f.WF≤5520889; omega) ncap S Az deg onF many agree forced gap).trans gapPlan336_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan337 _ _ gapPlan337_q1 (by decide) f lift seed (by change 5520890≤f.WF; omega) (by change f.WF≤5521017; omega) ncap S Az deg onF many agree forced gap).trans gapPlan337_deg
    ·
      by_cases split5521273 : f.WF≤5521273
      ·
        by_cases split5521145 : f.WF≤5521145
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan338 _ _ gapPlan338_q1 (by decide) f lift seed (by change 5521018≤f.WF; omega) (by change f.WF≤5521145; omega) ncap S Az deg onF many agree forced gap).trans gapPlan338_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan339 _ _ gapPlan339_q1 (by decide) f lift seed (by change 5521146≤f.WF; omega) (by change f.WF≤5521273; omega) ncap S Az deg onF many agree forced gap).trans gapPlan339_deg
      ·
        by_cases split5521401 : f.WF≤5521401
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan340 _ _ gapPlan340_q1 (by decide) f lift seed (by change 5521274≤f.WF; omega) (by change f.WF≤5521401; omega) ncap S Az deg onF many agree forced gap).trans gapPlan340_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan341 _ _ gapPlan341_q1 (by decide) f lift seed (by change 5521402≤f.WF; omega) (by change f.WF≤5521529; omega) ncap S Az deg onF many agree forced gap).trans gapPlan341_deg
  ·
    by_cases split5521785 : f.WF≤5521785
    ·
      by_cases split5521657 : f.WF≤5521657
      ·
        by_cases split5521593 : f.WF≤5521593
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan342 _ _ gapPlan342_q1 (by decide) f lift seed (by change 5521530≤f.WF; omega) (by change f.WF≤5521593; omega) ncap S Az deg onF many agree forced gap).trans gapPlan342_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan343 _ _ gapPlan343_q1 (by decide) f lift seed (by change 5521594≤f.WF; omega) (by change f.WF≤5521657; omega) ncap S Az deg onF many agree forced gap).trans gapPlan343_deg
      ·
        by_cases split5521721 : f.WF≤5521721
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan344 _ _ gapPlan344_q1 (by decide) f lift seed (by change 5521658≤f.WF; omega) (by change f.WF≤5521721; omega) ncap S Az deg onF many agree forced gap).trans gapPlan344_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan345 _ _ gapPlan345_q1 (by decide) f lift seed (by change 5521722≤f.WF; omega) (by change f.WF≤5521785; omega) ncap S Az deg onF many agree forced gap).trans gapPlan345_deg
    ·
      by_cases split5521913 : f.WF≤5521913
      ·
        by_cases split5521849 : f.WF≤5521849
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan346 _ _ gapPlan346_q1 (by decide) f lift seed (by change 5521786≤f.WF; omega) (by change f.WF≤5521849; omega) ncap S Az deg onF many agree forced gap).trans gapPlan346_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan347 _ _ gapPlan347_q1 (by decide) f lift seed (by change 5521850≤f.WF; omega) (by change f.WF≤5521913; omega) ncap S Az deg onF many agree forced gap).trans gapPlan347_deg
      ·
        by_cases split5522041 : f.WF≤5522041
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan348 _ _ gapPlan348_q1 (by decide) f lift seed (by change 5521914≤f.WF; omega) (by change f.WF≤5522041; omega) ncap S Az deg onF many agree forced gap).trans gapPlan348_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan349 _ _ gapPlan349_q1 (by decide) f lift seed (by change 5522042≤f.WF; omega) (by change f.WF≤5522169; omega) ncap S Az deg onF many agree forced gap).trans gapPlan349_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
