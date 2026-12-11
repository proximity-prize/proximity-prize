import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank11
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
theorem OriginalBand2R1S01Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5520634≤f.WF) (high : f.WF≤5523449)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481948≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,27000≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤499990000000000000*q := by
  by_cases split5521401 : f.WF≤5521401
  ·
    by_cases split5521017 : f.WF≤5521017
    ·
      by_cases split5520761 : f.WF≤5520761
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan227 _ _ _ gapPlan227_q1 f seed (by change 5520634≤f.WF; omega) (by change f.WF≤5520761; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan227 _ _ _ gapPlan227_q2 f seed (by change 5520634≤f.WF; omega) (by change f.WF≤5520761; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5520889 : f.WF≤5520889
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan228 _ _ _ gapPlan228_q1 f seed (by change 5520762≤f.WF; omega) (by change f.WF≤5520889; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan228 _ _ _ gapPlan228_q2 f seed (by change 5520762≤f.WF; omega) (by change f.WF≤5520889; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan229 _ _ _ gapPlan229_q1 f seed (by change 5520890≤f.WF; omega) (by change f.WF≤5521017; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan229 _ _ _ gapPlan229_q2 f seed (by change 5520890≤f.WF; omega) (by change f.WF≤5521017; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5521145 : f.WF≤5521145
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan230 _ _ _ gapPlan230_q1 f seed (by change 5521018≤f.WF; omega) (by change f.WF≤5521145; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan230 _ _ _ gapPlan230_q2 f seed (by change 5521018≤f.WF; omega) (by change f.WF≤5521145; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5521273 : f.WF≤5521273
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan231 _ _ _ gapPlan231_q1 f seed (by change 5521146≤f.WF; omega) (by change f.WF≤5521273; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan231 _ _ _ gapPlan231_q2 f seed (by change 5521146≤f.WF; omega) (by change f.WF≤5521273; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan232 _ _ _ gapPlan232_q1 f seed (by change 5521274≤f.WF; omega) (by change f.WF≤5521401; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan232 _ _ _ gapPlan232_q2 f seed (by change 5521274≤f.WF; omega) (by change f.WF≤5521401; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5521913 : f.WF≤5521913
    ·
      by_cases split5521529 : f.WF≤5521529
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan233 _ _ _ gapPlan233_q1 f seed (by change 5521402≤f.WF; omega) (by change f.WF≤5521529; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan233 _ _ _ gapPlan233_q2 f seed (by change 5521402≤f.WF; omega) (by change f.WF≤5521529; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5521657 : f.WF≤5521657
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan234 _ _ _ gapPlan234_q1 f seed (by change 5521530≤f.WF; omega) (by change f.WF≤5521657; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan234 _ _ _ gapPlan234_q2 f seed (by change 5521530≤f.WF; omega) (by change f.WF≤5521657; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan235 _ _ _ gapPlan235_q1 f seed (by change 5521658≤f.WF; omega) (by change f.WF≤5521913; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan235 _ _ _ gapPlan235_q2 f seed (by change 5521658≤f.WF; omega) (by change f.WF≤5521913; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5522425 : f.WF≤5522425
      ·
        by_cases split5522169 : f.WF≤5522169
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan236 _ _ _ gapPlan236_q1 f seed (by change 5521914≤f.WF; omega) (by change f.WF≤5522169; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan236 _ _ _ gapPlan236_q2 f seed (by change 5521914≤f.WF; omega) (by change f.WF≤5522169; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan237 _ _ _ gapPlan237_q1 f seed (by change 5522170≤f.WF; omega) (by change f.WF≤5522425; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan237 _ _ _ gapPlan237_q2 f seed (by change 5522170≤f.WF; omega) (by change f.WF≤5522425; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5522937 : f.WF≤5522937
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan238 _ _ _ gapPlan238_q1 f seed (by change 5522426≤f.WF; omega) (by change f.WF≤5522937; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan238 _ _ _ gapPlan238_q2 f seed (by change 5522426≤f.WF; omega) (by change f.WF≤5522937; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan239 _ _ _ gapPlan239_q1 f seed (by change 5522938≤f.WF; omega) (by change f.WF≤5523449; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan239 _ _ _ gapPlan239_q2 f seed (by change 5522938≤f.WF; omega) (by change f.WF≤5523449; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R1S01Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5520634 ≤ f.WF) (high : f.WF ≤ 5523449)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5521401 : f.WF≤5521401
  ·
    by_cases split5521017 : f.WF≤5521017
    ·
      by_cases split5520761 : f.WF≤5520761
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan227 _ _ gapPlan227_q1 (by decide) f lift seed (by change 5520634≤f.WF; omega) (by change f.WF≤5520761; omega) ncap S Az deg onF many agree forced gap).trans gapPlan227_deg
      ·
        by_cases split5520889 : f.WF≤5520889
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan228 _ _ gapPlan228_q1 (by decide) f lift seed (by change 5520762≤f.WF; omega) (by change f.WF≤5520889; omega) ncap S Az deg onF many agree forced gap).trans gapPlan228_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan229 _ _ gapPlan229_q1 (by decide) f lift seed (by change 5520890≤f.WF; omega) (by change f.WF≤5521017; omega) ncap S Az deg onF many agree forced gap).trans gapPlan229_deg
    ·
      by_cases split5521145 : f.WF≤5521145
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan230 _ _ gapPlan230_q1 (by decide) f lift seed (by change 5521018≤f.WF; omega) (by change f.WF≤5521145; omega) ncap S Az deg onF many agree forced gap).trans gapPlan230_deg
      ·
        by_cases split5521273 : f.WF≤5521273
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan231 _ _ gapPlan231_q1 (by decide) f lift seed (by change 5521146≤f.WF; omega) (by change f.WF≤5521273; omega) ncap S Az deg onF many agree forced gap).trans gapPlan231_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan232 _ _ gapPlan232_q1 (by decide) f lift seed (by change 5521274≤f.WF; omega) (by change f.WF≤5521401; omega) ncap S Az deg onF many agree forced gap).trans gapPlan232_deg
  ·
    by_cases split5521913 : f.WF≤5521913
    ·
      by_cases split5521529 : f.WF≤5521529
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan233 _ _ gapPlan233_q1 (by decide) f lift seed (by change 5521402≤f.WF; omega) (by change f.WF≤5521529; omega) ncap S Az deg onF many agree forced gap).trans gapPlan233_deg
      ·
        by_cases split5521657 : f.WF≤5521657
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan234 _ _ gapPlan234_q1 (by decide) f lift seed (by change 5521530≤f.WF; omega) (by change f.WF≤5521657; omega) ncap S Az deg onF many agree forced gap).trans gapPlan234_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan235 _ _ gapPlan235_q1 (by decide) f lift seed (by change 5521658≤f.WF; omega) (by change f.WF≤5521913; omega) ncap S Az deg onF many agree forced gap).trans gapPlan235_deg
    ·
      by_cases split5522425 : f.WF≤5522425
      ·
        by_cases split5522169 : f.WF≤5522169
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan236 _ _ gapPlan236_q1 (by decide) f lift seed (by change 5521914≤f.WF; omega) (by change f.WF≤5522169; omega) ncap S Az deg onF many agree forced gap).trans gapPlan236_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan237 _ _ gapPlan237_q1 (by decide) f lift seed (by change 5522170≤f.WF; omega) (by change f.WF≤5522425; omega) ncap S Az deg onF many agree forced gap).trans gapPlan237_deg
      ·
        by_cases split5522937 : f.WF≤5522937
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan238 _ _ gapPlan238_q1 (by decide) f lift seed (by change 5522426≤f.WF; omega) (by change f.WF≤5522937; omega) ncap S Az deg onF many agree forced gap).trans gapPlan238_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan239 _ _ gapPlan239_q1 (by decide) f lift seed (by change 5522938≤f.WF; omega) (by change f.WF≤5523449; omega) ncap S Az deg onF many agree forced gap).trans gapPlan239_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
