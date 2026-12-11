import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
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
theorem OriginalBand2R0S06Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5515962≤f.WF) (high : f.WF≤5516281)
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
  by_cases split5516153 : f.WF≤5516153
  ·
    by_cases split5516025 : f.WF≤5516025
    ·
      rcases hq with rfl|rfl
      · exact labels_of_ticket (Or.inl rfl) gapPlan205 _ _ _ gapPlan205_q1 f seed (by change 5515962≤f.WF; omega) (by change f.WF≤5516025; omega) ncap S P Az deg onF many agree bad forced gap
      · exact labels_of_ticket (Or.inr rfl) gapPlan205 _ _ _ gapPlan205_q2 f seed (by change 5515962≤f.WF; omega) (by change f.WF≤5516025; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5516089 : f.WF≤5516089
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan206 _ _ _ gapPlan206_q1 f seed (by change 5516026≤f.WF; omega) (by change f.WF≤5516089; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan206 _ _ _ gapPlan206_q2 f seed (by change 5516026≤f.WF; omega) (by change f.WF≤5516089; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan207 _ _ _ gapPlan207_q1 f seed (by change 5516090≤f.WF; omega) (by change f.WF≤5516153; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan207 _ _ _ gapPlan207_q2 f seed (by change 5516090≤f.WF; omega) (by change f.WF≤5516153; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5516217 : f.WF≤5516217
    ·
      rcases hq with rfl|rfl
      · exact labels_of_ticket (Or.inl rfl) gapPlan208 _ _ _ gapPlan208_q1 f seed (by change 5516154≤f.WF; omega) (by change f.WF≤5516217; omega) ncap S P Az deg onF many agree bad forced gap
      · exact labels_of_ticket (Or.inr rfl) gapPlan208 _ _ _ gapPlan208_q2 f seed (by change 5516154≤f.WF; omega) (by change f.WF≤5516217; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5516249 : f.WF≤5516249
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan209 _ _ _ gapPlan209_q1 f seed (by change 5516218≤f.WF; omega) (by change f.WF≤5516249; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan209 _ _ _ gapPlan209_q2 f seed (by change 5516218≤f.WF; omega) (by change f.WF≤5516249; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan210 _ _ _ gapPlan210_q1 f seed (by change 5516250≤f.WF; omega) (by change f.WF≤5516281; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan210 _ _ _ gapPlan210_q2 f seed (by change 5516250≤f.WF; omega) (by change f.WF≤5516281; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R0S06Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5515962 ≤ f.WF) (high : f.WF ≤ 5516281)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5516153 : f.WF≤5516153
  ·
    by_cases split5516025 : f.WF≤5516025
    ·
      exact (B6412ExactScalar.scalar_of_ticket gapPlan205 _ _ gapPlan205_q1 (by decide) f lift seed (by change 5515962≤f.WF; omega) (by change f.WF≤5516025; omega) ncap S Az deg onF many agree forced gap).trans gapPlan205_deg
    ·
      by_cases split5516089 : f.WF≤5516089
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan206 _ _ gapPlan206_q1 (by decide) f lift seed (by change 5516026≤f.WF; omega) (by change f.WF≤5516089; omega) ncap S Az deg onF many agree forced gap).trans gapPlan206_deg
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan207 _ _ gapPlan207_q1 (by decide) f lift seed (by change 5516090≤f.WF; omega) (by change f.WF≤5516153; omega) ncap S Az deg onF many agree forced gap).trans gapPlan207_deg
  ·
    by_cases split5516217 : f.WF≤5516217
    ·
      exact (B6412ExactScalar.scalar_of_ticket gapPlan208 _ _ gapPlan208_q1 (by decide) f lift seed (by change 5516154≤f.WF; omega) (by change f.WF≤5516217; omega) ncap S Az deg onF many agree forced gap).trans gapPlan208_deg
    ·
      by_cases split5516249 : f.WF≤5516249
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan209 _ _ gapPlan209_q1 (by decide) f lift seed (by change 5516218≤f.WF; omega) (by change f.WF≤5516249; omega) ncap S Az deg onF many agree forced gap).trans gapPlan209_deg
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan210 _ _ gapPlan210_q1 (by decide) f lift seed (by change 5516250≤f.WF; omega) (by change f.WF≤5516281; omega) ncap S Az deg onF many agree forced gap).trans gapPlan210_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
