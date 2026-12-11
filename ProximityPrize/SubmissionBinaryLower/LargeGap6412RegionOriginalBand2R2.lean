import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand2R2S00
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand2R2S01
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand2R2S02
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand2R2S03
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
theorem OriginalBand2R2Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5523450≤f.WF) (high : f.WF≤5872020)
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
  by_cases split5698553 : f.WF≤5698553
  ·
    by_cases split5567481 : f.WF≤5567481
    ·
      exact OriginalBand2R2S00Labels hq f seed (by change 5523450≤f.WF; omega) (by change f.WF≤5567481; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      exact OriginalBand2R2S01Labels hq f seed (by change 5567482≤f.WF; omega) (by change f.WF≤5698553; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5829625 : f.WF≤5829625
    ·
      exact OriginalBand2R2S02Labels hq f seed (by change 5698554≤f.WF; omega) (by change f.WF≤5829625; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      exact OriginalBand2R2S03Labels hq f seed (by change 5829626≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R2Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5523450 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5698553 : f.WF≤5698553
  ·
    by_cases split5567481 : f.WF≤5567481
    ·
      exact OriginalBand2R2S00Scalar f lift seed (by change 5523450≤f.WF; omega) (by change f.WF≤5567481; omega) ncap S Az deg onF many agree forced gap
    ·
      exact OriginalBand2R2S01Scalar f lift seed (by change 5567482≤f.WF; omega) (by change f.WF≤5698553; omega) ncap S Az deg onF many agree forced gap
  ·
    by_cases split5829625 : f.WF≤5829625
    ·
      exact OriginalBand2R2S02Scalar f lift seed (by change 5698554≤f.WF; omega) (by change f.WF≤5829625; omega) ncap S Az deg onF many agree forced gap
    ·
      exact OriginalBand2R2S03Scalar f lift seed (by change 5829626≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S Az deg onF many agree forced gap
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
