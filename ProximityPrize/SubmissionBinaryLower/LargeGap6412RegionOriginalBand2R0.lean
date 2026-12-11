import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand2R0S00
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand2R0S01
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand2R0S02
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand2R0S03
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand2R0S04
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand2R0S05
import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverOriginalBand2R0S06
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
theorem OriginalBand2R0Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5516281)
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
  by_cases split5498873 : f.WF≤5498873
  ·
    by_cases split5373945 : f.WF≤5373945
    ·
      exact OriginalBand2R0S00Labels hq f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5373945; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5468153 : f.WF≤5468153
      ·
        exact OriginalBand2R0S01Labels hq f seed (by change 5373946≤f.WF; omega) (by change f.WF≤5468153; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        exact OriginalBand2R0S02Labels hq f seed (by change 5468154≤f.WF; omega) (by change f.WF≤5498873; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5514361 : f.WF≤5514361
    ·
      by_cases split5510137 : f.WF≤5510137
      ·
        exact OriginalBand2R0S03Labels hq f seed (by change 5498874≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        exact OriginalBand2R0S04Labels hq f seed (by change 5510138≤f.WF; omega) (by change f.WF≤5514361; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5515961 : f.WF≤5515961
      ·
        exact OriginalBand2R0S05Labels hq f seed (by change 5514362≤f.WF; omega) (by change f.WF≤5515961; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        exact OriginalBand2R0S06Labels hq f seed (by change 5515962≤f.WF; omega) (by change f.WF≤5516281; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R0Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5516281)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5498873 : f.WF≤5498873
  ·
    by_cases split5373945 : f.WF≤5373945
    ·
      exact OriginalBand2R0S00Scalar f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5373945; omega) ncap S Az deg onF many agree forced gap
    ·
      by_cases split5468153 : f.WF≤5468153
      ·
        exact OriginalBand2R0S01Scalar f lift seed (by change 5373946≤f.WF; omega) (by change f.WF≤5468153; omega) ncap S Az deg onF many agree forced gap
      ·
        exact OriginalBand2R0S02Scalar f lift seed (by change 5468154≤f.WF; omega) (by change f.WF≤5498873; omega) ncap S Az deg onF many agree forced gap
  ·
    by_cases split5514361 : f.WF≤5514361
    ·
      by_cases split5510137 : f.WF≤5510137
      ·
        exact OriginalBand2R0S03Scalar f lift seed (by change 5498874≤f.WF; omega) (by change f.WF≤5510137; omega) ncap S Az deg onF many agree forced gap
      ·
        exact OriginalBand2R0S04Scalar f lift seed (by change 5510138≤f.WF; omega) (by change f.WF≤5514361; omega) ncap S Az deg onF many agree forced gap
    ·
      by_cases split5515961 : f.WF≤5515961
      ·
        exact OriginalBand2R0S05Scalar f lift seed (by change 5514362≤f.WF; omega) (by change f.WF≤5515961; omega) ncap S Az deg onF many agree forced gap
      ·
        exact OriginalBand2R0S06Scalar f lift seed (by change 5515962≤f.WF; omega) (by change f.WF≤5516281; omega) ncap S Az deg onF many agree forced gap
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
