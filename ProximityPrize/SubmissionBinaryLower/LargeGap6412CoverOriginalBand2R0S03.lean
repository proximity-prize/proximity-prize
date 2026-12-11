import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank07
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank08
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
theorem OriginalBand2R0S03Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5498874≤f.WF) (high : f.WF≤5510137)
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
  by_cases split5506041 : f.WF≤5506041
  ·
    by_cases split5502969 : f.WF≤5502969
    ·
      by_cases split5500921 : f.WF≤5500921
      ·
        by_cases split5499897 : f.WF≤5499897
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan157 _ _ _ gapPlan157_q1 f seed (by change 5498874≤f.WF; omega) (by change f.WF≤5499897; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan157 _ _ _ gapPlan157_q2 f seed (by change 5498874≤f.WF; omega) (by change f.WF≤5499897; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan158 _ _ _ gapPlan158_q1 f seed (by change 5499898≤f.WF; omega) (by change f.WF≤5500921; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan158 _ _ _ gapPlan158_q2 f seed (by change 5499898≤f.WF; omega) (by change f.WF≤5500921; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5501945 : f.WF≤5501945
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan159 _ _ _ gapPlan159_q1 f seed (by change 5500922≤f.WF; omega) (by change f.WF≤5501945; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan159 _ _ _ gapPlan159_q2 f seed (by change 5500922≤f.WF; omega) (by change f.WF≤5501945; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan160 _ _ _ gapPlan160_q1 f seed (by change 5501946≤f.WF; omega) (by change f.WF≤5502969; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan160 _ _ _ gapPlan160_q2 f seed (by change 5501946≤f.WF; omega) (by change f.WF≤5502969; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5505017 : f.WF≤5505017
      ·
        by_cases split5503993 : f.WF≤5503993
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan161 _ _ _ gapPlan161_q1 f seed (by change 5502970≤f.WF; omega) (by change f.WF≤5503993; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan161 _ _ _ gapPlan161_q2 f seed (by change 5502970≤f.WF; omega) (by change f.WF≤5503993; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan162 _ _ _ gapPlan162_q1 f seed (by change 5503994≤f.WF; omega) (by change f.WF≤5505017; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan162 _ _ _ gapPlan162_q2 f seed (by change 5503994≤f.WF; omega) (by change f.WF≤5505017; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5505529 : f.WF≤5505529
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan163 _ _ _ gapPlan163_q1 f seed (by change 5505018≤f.WF; omega) (by change f.WF≤5505529; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan163 _ _ _ gapPlan163_q2 f seed (by change 5505018≤f.WF; omega) (by change f.WF≤5505529; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan164 _ _ _ gapPlan164_q1 f seed (by change 5505530≤f.WF; omega) (by change f.WF≤5506041; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan164 _ _ _ gapPlan164_q2 f seed (by change 5505530≤f.WF; omega) (by change f.WF≤5506041; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5508089 : f.WF≤5508089
    ·
      by_cases split5507065 : f.WF≤5507065
      ·
        by_cases split5506553 : f.WF≤5506553
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan165 _ _ _ gapPlan165_q1 f seed (by change 5506042≤f.WF; omega) (by change f.WF≤5506553; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan165 _ _ _ gapPlan165_q2 f seed (by change 5506042≤f.WF; omega) (by change f.WF≤5506553; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan166 _ _ _ gapPlan166_q1 f seed (by change 5506554≤f.WF; omega) (by change f.WF≤5507065; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan166 _ _ _ gapPlan166_q2 f seed (by change 5506554≤f.WF; omega) (by change f.WF≤5507065; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5507577 : f.WF≤5507577
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan167 _ _ _ gapPlan167_q1 f seed (by change 5507066≤f.WF; omega) (by change f.WF≤5507577; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan167 _ _ _ gapPlan167_q2 f seed (by change 5507066≤f.WF; omega) (by change f.WF≤5507577; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan168 _ _ _ gapPlan168_q1 f seed (by change 5507578≤f.WF; omega) (by change f.WF≤5508089; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan168 _ _ _ gapPlan168_q2 f seed (by change 5507578≤f.WF; omega) (by change f.WF≤5508089; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5509113 : f.WF≤5509113
      ·
        by_cases split5508601 : f.WF≤5508601
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan169 _ _ _ gapPlan169_q1 f seed (by change 5508090≤f.WF; omega) (by change f.WF≤5508601; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan169 _ _ _ gapPlan169_q2 f seed (by change 5508090≤f.WF; omega) (by change f.WF≤5508601; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan170 _ _ _ gapPlan170_q1 f seed (by change 5508602≤f.WF; omega) (by change f.WF≤5509113; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan170 _ _ _ gapPlan170_q2 f seed (by change 5508602≤f.WF; omega) (by change f.WF≤5509113; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5509625 : f.WF≤5509625
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan171 _ _ _ gapPlan171_q1 f seed (by change 5509114≤f.WF; omega) (by change f.WF≤5509625; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan171 _ _ _ gapPlan171_q2 f seed (by change 5509114≤f.WF; omega) (by change f.WF≤5509625; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan172 _ _ _ gapPlan172_q1 f seed (by change 5509626≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan172 _ _ _ gapPlan172_q2 f seed (by change 5509626≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R0S03Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5498874 ≤ f.WF) (high : f.WF ≤ 5510137)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5506041 : f.WF≤5506041
  ·
    by_cases split5502969 : f.WF≤5502969
    ·
      by_cases split5500921 : f.WF≤5500921
      ·
        by_cases split5499897 : f.WF≤5499897
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan157 _ _ gapPlan157_q1 (by decide) f lift seed (by change 5498874≤f.WF; omega) (by change f.WF≤5499897; omega) ncap S Az deg onF many agree forced gap).trans gapPlan157_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan158 _ _ gapPlan158_q1 (by decide) f lift seed (by change 5499898≤f.WF; omega) (by change f.WF≤5500921; omega) ncap S Az deg onF many agree forced gap).trans gapPlan158_deg
      ·
        by_cases split5501945 : f.WF≤5501945
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan159 _ _ gapPlan159_q1 (by decide) f lift seed (by change 5500922≤f.WF; omega) (by change f.WF≤5501945; omega) ncap S Az deg onF many agree forced gap).trans gapPlan159_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan160 _ _ gapPlan160_q1 (by decide) f lift seed (by change 5501946≤f.WF; omega) (by change f.WF≤5502969; omega) ncap S Az deg onF many agree forced gap).trans gapPlan160_deg
    ·
      by_cases split5505017 : f.WF≤5505017
      ·
        by_cases split5503993 : f.WF≤5503993
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan161 _ _ gapPlan161_q1 (by decide) f lift seed (by change 5502970≤f.WF; omega) (by change f.WF≤5503993; omega) ncap S Az deg onF many agree forced gap).trans gapPlan161_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan162 _ _ gapPlan162_q1 (by decide) f lift seed (by change 5503994≤f.WF; omega) (by change f.WF≤5505017; omega) ncap S Az deg onF many agree forced gap).trans gapPlan162_deg
      ·
        by_cases split5505529 : f.WF≤5505529
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan163 _ _ gapPlan163_q1 (by decide) f lift seed (by change 5505018≤f.WF; omega) (by change f.WF≤5505529; omega) ncap S Az deg onF many agree forced gap).trans gapPlan163_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan164 _ _ gapPlan164_q1 (by decide) f lift seed (by change 5505530≤f.WF; omega) (by change f.WF≤5506041; omega) ncap S Az deg onF many agree forced gap).trans gapPlan164_deg
  ·
    by_cases split5508089 : f.WF≤5508089
    ·
      by_cases split5507065 : f.WF≤5507065
      ·
        by_cases split5506553 : f.WF≤5506553
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan165 _ _ gapPlan165_q1 (by decide) f lift seed (by change 5506042≤f.WF; omega) (by change f.WF≤5506553; omega) ncap S Az deg onF many agree forced gap).trans gapPlan165_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan166 _ _ gapPlan166_q1 (by decide) f lift seed (by change 5506554≤f.WF; omega) (by change f.WF≤5507065; omega) ncap S Az deg onF many agree forced gap).trans gapPlan166_deg
      ·
        by_cases split5507577 : f.WF≤5507577
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan167 _ _ gapPlan167_q1 (by decide) f lift seed (by change 5507066≤f.WF; omega) (by change f.WF≤5507577; omega) ncap S Az deg onF many agree forced gap).trans gapPlan167_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan168 _ _ gapPlan168_q1 (by decide) f lift seed (by change 5507578≤f.WF; omega) (by change f.WF≤5508089; omega) ncap S Az deg onF many agree forced gap).trans gapPlan168_deg
    ·
      by_cases split5509113 : f.WF≤5509113
      ·
        by_cases split5508601 : f.WF≤5508601
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan169 _ _ gapPlan169_q1 (by decide) f lift seed (by change 5508090≤f.WF; omega) (by change f.WF≤5508601; omega) ncap S Az deg onF many agree forced gap).trans gapPlan169_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan170 _ _ gapPlan170_q1 (by decide) f lift seed (by change 5508602≤f.WF; omega) (by change f.WF≤5509113; omega) ncap S Az deg onF many agree forced gap).trans gapPlan170_deg
      ·
        by_cases split5509625 : f.WF≤5509625
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan171 _ _ gapPlan171_q1 (by decide) f lift seed (by change 5509114≤f.WF; omega) (by change f.WF≤5509625; omega) ncap S Az deg onF many agree forced gap).trans gapPlan171_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan172 _ _ gapPlan172_q1 (by decide) f lift seed (by change 5509626≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S Az deg onF many agree forced gap).trans gapPlan172_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
