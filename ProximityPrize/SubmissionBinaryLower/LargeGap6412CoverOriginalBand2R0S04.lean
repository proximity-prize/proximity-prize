import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank08
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank09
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
theorem OriginalBand2R0S04Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5510138≤f.WF) (high : f.WF≤5514361)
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
  by_cases split5512697 : f.WF≤5512697
  ·
    by_cases split5511673 : f.WF≤5511673
    ·
      by_cases split5511161 : f.WF≤5511161
      ·
        by_cases split5510649 : f.WF≤5510649
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan173 _ _ _ gapPlan173_q1 f seed (by change 5510138≤f.WF; omega) (by change f.WF≤5510649; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan173 _ _ _ gapPlan173_q2 f seed (by change 5510138≤f.WF; omega) (by change f.WF≤5510649; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan174 _ _ _ gapPlan174_q1 f seed (by change 5510650≤f.WF; omega) (by change f.WF≤5511161; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan174 _ _ _ gapPlan174_q2 f seed (by change 5510650≤f.WF; omega) (by change f.WF≤5511161; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5511417 : f.WF≤5511417
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan175 _ _ _ gapPlan175_q1 f seed (by change 5511162≤f.WF; omega) (by change f.WF≤5511417; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan175 _ _ _ gapPlan175_q2 f seed (by change 5511162≤f.WF; omega) (by change f.WF≤5511417; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan176 _ _ _ gapPlan176_q1 f seed (by change 5511418≤f.WF; omega) (by change f.WF≤5511673; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan176 _ _ _ gapPlan176_q2 f seed (by change 5511418≤f.WF; omega) (by change f.WF≤5511673; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5512185 : f.WF≤5512185
      ·
        by_cases split5511929 : f.WF≤5511929
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan177 _ _ _ gapPlan177_q1 f seed (by change 5511674≤f.WF; omega) (by change f.WF≤5511929; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan177 _ _ _ gapPlan177_q2 f seed (by change 5511674≤f.WF; omega) (by change f.WF≤5511929; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan178 _ _ _ gapPlan178_q1 f seed (by change 5511930≤f.WF; omega) (by change f.WF≤5512185; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan178 _ _ _ gapPlan178_q2 f seed (by change 5511930≤f.WF; omega) (by change f.WF≤5512185; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5512441 : f.WF≤5512441
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan179 _ _ _ gapPlan179_q1 f seed (by change 5512186≤f.WF; omega) (by change f.WF≤5512441; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan179 _ _ _ gapPlan179_q2 f seed (by change 5512186≤f.WF; omega) (by change f.WF≤5512441; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan180 _ _ _ gapPlan180_q1 f seed (by change 5512442≤f.WF; omega) (by change f.WF≤5512697; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan180 _ _ _ gapPlan180_q2 f seed (by change 5512442≤f.WF; omega) (by change f.WF≤5512697; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5513721 : f.WF≤5513721
    ·
      by_cases split5513209 : f.WF≤5513209
      ·
        by_cases split5512953 : f.WF≤5512953
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan181 _ _ _ gapPlan181_q1 f seed (by change 5512698≤f.WF; omega) (by change f.WF≤5512953; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan181 _ _ _ gapPlan181_q2 f seed (by change 5512698≤f.WF; omega) (by change f.WF≤5512953; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan182 _ _ _ gapPlan182_q1 f seed (by change 5512954≤f.WF; omega) (by change f.WF≤5513209; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan182 _ _ _ gapPlan182_q2 f seed (by change 5512954≤f.WF; omega) (by change f.WF≤5513209; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5513465 : f.WF≤5513465
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan183 _ _ _ gapPlan183_q1 f seed (by change 5513210≤f.WF; omega) (by change f.WF≤5513465; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan183 _ _ _ gapPlan183_q2 f seed (by change 5513210≤f.WF; omega) (by change f.WF≤5513465; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan184 _ _ _ gapPlan184_q1 f seed (by change 5513466≤f.WF; omega) (by change f.WF≤5513721; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan184 _ _ _ gapPlan184_q2 f seed (by change 5513466≤f.WF; omega) (by change f.WF≤5513721; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5514105 : f.WF≤5514105
      ·
        by_cases split5513977 : f.WF≤5513977
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan185 _ _ _ gapPlan185_q1 f seed (by change 5513722≤f.WF; omega) (by change f.WF≤5513977; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan185 _ _ _ gapPlan185_q2 f seed (by change 5513722≤f.WF; omega) (by change f.WF≤5513977; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan186 _ _ _ gapPlan186_q1 f seed (by change 5513978≤f.WF; omega) (by change f.WF≤5514105; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan186 _ _ _ gapPlan186_q2 f seed (by change 5513978≤f.WF; omega) (by change f.WF≤5514105; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5514233 : f.WF≤5514233
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan187 _ _ _ gapPlan187_q1 f seed (by change 5514106≤f.WF; omega) (by change f.WF≤5514233; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan187 _ _ _ gapPlan187_q2 f seed (by change 5514106≤f.WF; omega) (by change f.WF≤5514233; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan188 _ _ _ gapPlan188_q1 f seed (by change 5514234≤f.WF; omega) (by change f.WF≤5514361; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan188 _ _ _ gapPlan188_q2 f seed (by change 5514234≤f.WF; omega) (by change f.WF≤5514361; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R0S04Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5510138 ≤ f.WF) (high : f.WF ≤ 5514361)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5512697 : f.WF≤5512697
  ·
    by_cases split5511673 : f.WF≤5511673
    ·
      by_cases split5511161 : f.WF≤5511161
      ·
        by_cases split5510649 : f.WF≤5510649
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan173 _ _ gapPlan173_q1 (by decide) f lift seed (by change 5510138≤f.WF; omega) (by change f.WF≤5510649; omega) ncap S Az deg onF many agree forced gap).trans gapPlan173_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan174 _ _ gapPlan174_q1 (by decide) f lift seed (by change 5510650≤f.WF; omega) (by change f.WF≤5511161; omega) ncap S Az deg onF many agree forced gap).trans gapPlan174_deg
      ·
        by_cases split5511417 : f.WF≤5511417
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan175 _ _ gapPlan175_q1 (by decide) f lift seed (by change 5511162≤f.WF; omega) (by change f.WF≤5511417; omega) ncap S Az deg onF many agree forced gap).trans gapPlan175_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan176 _ _ gapPlan176_q1 (by decide) f lift seed (by change 5511418≤f.WF; omega) (by change f.WF≤5511673; omega) ncap S Az deg onF many agree forced gap).trans gapPlan176_deg
    ·
      by_cases split5512185 : f.WF≤5512185
      ·
        by_cases split5511929 : f.WF≤5511929
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan177 _ _ gapPlan177_q1 (by decide) f lift seed (by change 5511674≤f.WF; omega) (by change f.WF≤5511929; omega) ncap S Az deg onF many agree forced gap).trans gapPlan177_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan178 _ _ gapPlan178_q1 (by decide) f lift seed (by change 5511930≤f.WF; omega) (by change f.WF≤5512185; omega) ncap S Az deg onF many agree forced gap).trans gapPlan178_deg
      ·
        by_cases split5512441 : f.WF≤5512441
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan179 _ _ gapPlan179_q1 (by decide) f lift seed (by change 5512186≤f.WF; omega) (by change f.WF≤5512441; omega) ncap S Az deg onF many agree forced gap).trans gapPlan179_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan180 _ _ gapPlan180_q1 (by decide) f lift seed (by change 5512442≤f.WF; omega) (by change f.WF≤5512697; omega) ncap S Az deg onF many agree forced gap).trans gapPlan180_deg
  ·
    by_cases split5513721 : f.WF≤5513721
    ·
      by_cases split5513209 : f.WF≤5513209
      ·
        by_cases split5512953 : f.WF≤5512953
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan181 _ _ gapPlan181_q1 (by decide) f lift seed (by change 5512698≤f.WF; omega) (by change f.WF≤5512953; omega) ncap S Az deg onF many agree forced gap).trans gapPlan181_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan182 _ _ gapPlan182_q1 (by decide) f lift seed (by change 5512954≤f.WF; omega) (by change f.WF≤5513209; omega) ncap S Az deg onF many agree forced gap).trans gapPlan182_deg
      ·
        by_cases split5513465 : f.WF≤5513465
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan183 _ _ gapPlan183_q1 (by decide) f lift seed (by change 5513210≤f.WF; omega) (by change f.WF≤5513465; omega) ncap S Az deg onF many agree forced gap).trans gapPlan183_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan184 _ _ gapPlan184_q1 (by decide) f lift seed (by change 5513466≤f.WF; omega) (by change f.WF≤5513721; omega) ncap S Az deg onF many agree forced gap).trans gapPlan184_deg
    ·
      by_cases split5514105 : f.WF≤5514105
      ·
        by_cases split5513977 : f.WF≤5513977
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan185 _ _ gapPlan185_q1 (by decide) f lift seed (by change 5513722≤f.WF; omega) (by change f.WF≤5513977; omega) ncap S Az deg onF many agree forced gap).trans gapPlan185_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan186 _ _ gapPlan186_q1 (by decide) f lift seed (by change 5513978≤f.WF; omega) (by change f.WF≤5514105; omega) ncap S Az deg onF many agree forced gap).trans gapPlan186_deg
      ·
        by_cases split5514233 : f.WF≤5514233
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan187 _ _ gapPlan187_q1 (by decide) f lift seed (by change 5514106≤f.WF; omega) (by change f.WF≤5514233; omega) ncap S Az deg onF many agree forced gap).trans gapPlan187_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan188 _ _ gapPlan188_q1 (by decide) f lift seed (by change 5514234≤f.WF; omega) (by change f.WF≤5514361; omega) ncap S Az deg onF many agree forced gap).trans gapPlan188_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
