import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank14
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
theorem RaisedBand1R1S00Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5451258≤f.WF) (high : f.WF≤5453561)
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
  by_cases split5452793 : f.WF≤5452793
  ·
    by_cases split5452281 : f.WF≤5452281
    ·
      by_cases split5451769 : f.WF≤5451769
      ·
        by_cases split5451513 : f.WF≤5451513
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan294 _ _ _ gapPlan294_q1 f seed (by change 5451258≤f.WF; omega) (by change f.WF≤5451513; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan294 _ _ _ gapPlan294_q2 f seed (by change 5451258≤f.WF; omega) (by change f.WF≤5451513; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan295 _ _ _ gapPlan295_q1 f seed (by change 5451514≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan295 _ _ _ gapPlan295_q2 f seed (by change 5451514≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5452025 : f.WF≤5452025
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan296 _ _ _ gapPlan296_q1 f seed (by change 5451770≤f.WF; omega) (by change f.WF≤5452025; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan296 _ _ _ gapPlan296_q2 f seed (by change 5451770≤f.WF; omega) (by change f.WF≤5452025; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan297 _ _ _ gapPlan297_q1 f seed (by change 5452026≤f.WF; omega) (by change f.WF≤5452281; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan297 _ _ _ gapPlan297_q2 f seed (by change 5452026≤f.WF; omega) (by change f.WF≤5452281; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5452537 : f.WF≤5452537
      ·
        by_cases split5452409 : f.WF≤5452409
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan298 _ _ _ gapPlan298_q1 f seed (by change 5452282≤f.WF; omega) (by change f.WF≤5452409; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan298 _ _ _ gapPlan298_q2 f seed (by change 5452282≤f.WF; omega) (by change f.WF≤5452409; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan299 _ _ _ gapPlan299_q1 f seed (by change 5452410≤f.WF; omega) (by change f.WF≤5452537; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan299 _ _ _ gapPlan299_q2 f seed (by change 5452410≤f.WF; omega) (by change f.WF≤5452537; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5452665 : f.WF≤5452665
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan300 _ _ _ gapPlan300_q1 f seed (by change 5452538≤f.WF; omega) (by change f.WF≤5452665; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan300 _ _ _ gapPlan300_q2 f seed (by change 5452538≤f.WF; omega) (by change f.WF≤5452665; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan301 _ _ _ gapPlan301_q1 f seed (by change 5452666≤f.WF; omega) (by change f.WF≤5452793; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan301 _ _ _ gapPlan301_q2 f seed (by change 5452666≤f.WF; omega) (by change f.WF≤5452793; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5453305 : f.WF≤5453305
    ·
      by_cases split5453049 : f.WF≤5453049
      ·
        by_cases split5452921 : f.WF≤5452921
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan302 _ _ _ gapPlan302_q1 f seed (by change 5452794≤f.WF; omega) (by change f.WF≤5452921; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan302 _ _ _ gapPlan302_q2 f seed (by change 5452794≤f.WF; omega) (by change f.WF≤5452921; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan303 _ _ _ gapPlan303_q1 f seed (by change 5452922≤f.WF; omega) (by change f.WF≤5453049; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan303 _ _ _ gapPlan303_q2 f seed (by change 5452922≤f.WF; omega) (by change f.WF≤5453049; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5453177 : f.WF≤5453177
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan304 _ _ _ gapPlan304_q1 f seed (by change 5453050≤f.WF; omega) (by change f.WF≤5453177; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan304 _ _ _ gapPlan304_q2 f seed (by change 5453050≤f.WF; omega) (by change f.WF≤5453177; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan305 _ _ _ gapPlan305_q1 f seed (by change 5453178≤f.WF; omega) (by change f.WF≤5453305; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan305 _ _ _ gapPlan305_q2 f seed (by change 5453178≤f.WF; omega) (by change f.WF≤5453305; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5453433 : f.WF≤5453433
      ·
        by_cases split5453369 : f.WF≤5453369
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan306 _ _ _ gapPlan306_q1 f seed (by change 5453306≤f.WF; omega) (by change f.WF≤5453369; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan306 _ _ _ gapPlan306_q2 f seed (by change 5453306≤f.WF; omega) (by change f.WF≤5453369; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan307 _ _ _ gapPlan307_q1 f seed (by change 5453370≤f.WF; omega) (by change f.WF≤5453433; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan307 _ _ _ gapPlan307_q2 f seed (by change 5453370≤f.WF; omega) (by change f.WF≤5453433; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5453497 : f.WF≤5453497
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan308 _ _ _ gapPlan308_q1 f seed (by change 5453434≤f.WF; omega) (by change f.WF≤5453497; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan308 _ _ _ gapPlan308_q2 f seed (by change 5453434≤f.WF; omega) (by change f.WF≤5453497; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan309 _ _ _ gapPlan309_q1 f seed (by change 5453498≤f.WF; omega) (by change f.WF≤5453561; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan309 _ _ _ gapPlan309_q2 f seed (by change 5453498≤f.WF; omega) (by change f.WF≤5453561; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem RaisedBand1R1S00Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5451258 ≤ f.WF) (high : f.WF ≤ 5453561)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 21272 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5452793 : f.WF≤5452793
  ·
    by_cases split5452281 : f.WF≤5452281
    ·
      by_cases split5451769 : f.WF≤5451769
      ·
        by_cases split5451513 : f.WF≤5451513
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan294 _ _ gapPlan294_q1 (by decide) f lift seed (by change 5451258≤f.WF; omega) (by change f.WF≤5451513; omega) ncap S Az deg onF many agree forced gap).trans gapPlan294_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan295 _ _ gapPlan295_q1 (by decide) f lift seed (by change 5451514≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S Az deg onF many agree forced gap).trans gapPlan295_deg
      ·
        by_cases split5452025 : f.WF≤5452025
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan296 _ _ gapPlan296_q1 (by decide) f lift seed (by change 5451770≤f.WF; omega) (by change f.WF≤5452025; omega) ncap S Az deg onF many agree forced gap).trans gapPlan296_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan297 _ _ gapPlan297_q1 (by decide) f lift seed (by change 5452026≤f.WF; omega) (by change f.WF≤5452281; omega) ncap S Az deg onF many agree forced gap).trans gapPlan297_deg
    ·
      by_cases split5452537 : f.WF≤5452537
      ·
        by_cases split5452409 : f.WF≤5452409
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan298 _ _ gapPlan298_q1 (by decide) f lift seed (by change 5452282≤f.WF; omega) (by change f.WF≤5452409; omega) ncap S Az deg onF many agree forced gap).trans gapPlan298_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan299 _ _ gapPlan299_q1 (by decide) f lift seed (by change 5452410≤f.WF; omega) (by change f.WF≤5452537; omega) ncap S Az deg onF many agree forced gap).trans gapPlan299_deg
      ·
        by_cases split5452665 : f.WF≤5452665
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan300 _ _ gapPlan300_q1 (by decide) f lift seed (by change 5452538≤f.WF; omega) (by change f.WF≤5452665; omega) ncap S Az deg onF many agree forced gap).trans gapPlan300_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan301 _ _ gapPlan301_q1 (by decide) f lift seed (by change 5452666≤f.WF; omega) (by change f.WF≤5452793; omega) ncap S Az deg onF many agree forced gap).trans gapPlan301_deg
  ·
    by_cases split5453305 : f.WF≤5453305
    ·
      by_cases split5453049 : f.WF≤5453049
      ·
        by_cases split5452921 : f.WF≤5452921
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan302 _ _ gapPlan302_q1 (by decide) f lift seed (by change 5452794≤f.WF; omega) (by change f.WF≤5452921; omega) ncap S Az deg onF many agree forced gap).trans gapPlan302_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan303 _ _ gapPlan303_q1 (by decide) f lift seed (by change 5452922≤f.WF; omega) (by change f.WF≤5453049; omega) ncap S Az deg onF many agree forced gap).trans gapPlan303_deg
      ·
        by_cases split5453177 : f.WF≤5453177
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan304 _ _ gapPlan304_q1 (by decide) f lift seed (by change 5453050≤f.WF; omega) (by change f.WF≤5453177; omega) ncap S Az deg onF many agree forced gap).trans gapPlan304_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan305 _ _ gapPlan305_q1 (by decide) f lift seed (by change 5453178≤f.WF; omega) (by change f.WF≤5453305; omega) ncap S Az deg onF many agree forced gap).trans gapPlan305_deg
    ·
      by_cases split5453433 : f.WF≤5453433
      ·
        by_cases split5453369 : f.WF≤5453369
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan306 _ _ gapPlan306_q1 (by decide) f lift seed (by change 5453306≤f.WF; omega) (by change f.WF≤5453369; omega) ncap S Az deg onF many agree forced gap).trans gapPlan306_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan307 _ _ gapPlan307_q1 (by decide) f lift seed (by change 5453370≤f.WF; omega) (by change f.WF≤5453433; omega) ncap S Az deg onF many agree forced gap).trans gapPlan307_deg
      ·
        by_cases split5453497 : f.WF≤5453497
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan308 _ _ gapPlan308_q1 (by decide) f lift seed (by change 5453434≤f.WF; omega) (by change f.WF≤5453497; omega) ncap S Az deg onF many agree forced gap).trans gapPlan308_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan309 _ _ gapPlan309_q1 (by decide) f lift seed (by change 5453498≤f.WF; omega) (by change f.WF≤5453561; omega) ncap S Az deg onF many agree forced gap).trans gapPlan309_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
