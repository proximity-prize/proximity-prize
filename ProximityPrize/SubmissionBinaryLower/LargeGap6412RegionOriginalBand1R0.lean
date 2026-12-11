import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand1R0S00
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand1R0S01
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand1R0S02
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand1R0S03
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand1R0S04
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand1R0S05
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
theorem OriginalBand1R0Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5451257)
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
  by_cases split5443577 : f.WF≤5443577
  ·
    by_cases split5369849 : f.WF≤5369849
    ·
      exact OriginalBand1R0S00Labels hq f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5425145 : f.WF≤5425145
      ·
        exact OriginalBand1R0S01Labels hq f seed (by change 5369850≤f.WF; omega) (by change f.WF≤5425145; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        exact OriginalBand1R0S02Labels hq f seed (by change 5425146≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5449209 : f.WF≤5449209
    ·
      exact OriginalBand1R0S03Labels hq f seed (by change 5443578≤f.WF; omega) (by change f.WF≤5449209; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5450745 : f.WF≤5450745
      ·
        exact OriginalBand1R0S04Labels hq f seed (by change 5449210≤f.WF; omega) (by change f.WF≤5450745; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        exact OriginalBand1R0S05Labels hq f seed (by change 5450746≤f.WF; omega) (by change f.WF≤5451257; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand1R0Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5451257)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5443577 : f.WF≤5443577
  ·
    by_cases split5369849 : f.WF≤5369849
    ·
      exact OriginalBand1R0S00Scalar f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5369849; omega) ncap S Az deg onF many agree forced gap
    ·
      by_cases split5425145 : f.WF≤5425145
      ·
        exact OriginalBand1R0S01Scalar f lift seed (by change 5369850≤f.WF; omega) (by change f.WF≤5425145; omega) ncap S Az deg onF many agree forced gap
      ·
        exact OriginalBand1R0S02Scalar f lift seed (by change 5425146≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S Az deg onF many agree forced gap
  ·
    by_cases split5449209 : f.WF≤5449209
    ·
      exact OriginalBand1R0S03Scalar f lift seed (by change 5443578≤f.WF; omega) (by change f.WF≤5449209; omega) ncap S Az deg onF many agree forced gap
    ·
      by_cases split5450745 : f.WF≤5450745
      ·
        exact OriginalBand1R0S04Scalar f lift seed (by change 5449210≤f.WF; omega) (by change f.WF≤5450745; omega) ncap S Az deg onF many agree forced gap
      ·
        exact OriginalBand1R0S05Scalar f lift seed (by change 5450746≤f.WF; omega) (by change f.WF≤5451257; omega) ncap S Az deg onF many agree forced gap
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
