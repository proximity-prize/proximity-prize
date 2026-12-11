import ProximityPrize.SubmissionBinaryLower.LargeGap6412RegionOriginalBand1R0
import ProximityPrize.SubmissionBinaryLower.LargeGap6412RegionOriginalBand1R1
import ProximityPrize.SubmissionBinaryLower.LargeGap6412RegionOriginalBand2R0
import ProximityPrize.SubmissionBinaryLower.LargeGap6412RegionOriginalBand2R1
import ProximityPrize.SubmissionBinaryLower.LargeGap6412RegionOriginalBand2R2
import ProximityPrize.SubmissionBinaryLower.LargeGap6412RegionRaisedBand1R1
import ProximityPrize.SubmissionBinaryLower.LargeGap6412RegionRaisedBand2R1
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
theorem band1OriginalLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5454042)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481948≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤499990000000000000*q := by
  by_cases split5451257 : f.WF≤5451257
  ·
    exact (OriginalBand1R0Labels hq f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5451257; omega) ncap S P Az deg onF many agree bad forced (fun x hx => (show (20972:ℤ)≤20972 by decide).trans (gap x hx))).trans (Nat.mul_le_mul_right q (by decide))
  ·
    exact (OriginalBand1R1Labels hq f seed (by change 5451258≤f.WF; omega) (by change f.WF≤5454042; omega) ncap S P Az deg onF many agree bad forced (fun x hx => (show (20972:ℤ)≤20972 by decide).trans (gap x hx))).trans (Nat.mul_le_mul_right q (by decide))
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
theorem band1OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5454042)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5451257 : f.WF≤5451257
  ·
    exact OriginalBand1R0Scalar f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5451257; omega) ncap S Az deg onF many agree forced (fun x hx => (show (20972:ℤ)≤20972 by decide).trans (gap x hx))
  ·
    exact OriginalBand1R1Scalar f lift seed (by change 5451258≤f.WF; omega) (by change f.WF≤5454042; omega) ncap S Az deg onF many agree forced (fun x hx => (show (20972:ℤ)≤20972 by decide).trans (gap x hx))
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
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
theorem band2OriginalLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5872020)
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
  by_cases split5516281 : f.WF≤5516281
  ·
    exact (OriginalBand2R0Labels hq f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5516281; omega) ncap S P Az deg onF many agree bad forced (fun x hx => (show (27000:ℤ)≤27000 by decide).trans (gap x hx))).trans (Nat.mul_le_mul_right q (by decide))
  ·
    by_cases split5523449 : f.WF≤5523449
    ·
      exact (OriginalBand2R1Labels hq f seed (by change 5516282≤f.WF; omega) (by change f.WF≤5523449; omega) ncap S P Az deg onF many agree bad forced (fun x hx => (show (27000:ℤ)≤27000 by decide).trans (gap x hx))).trans (Nat.mul_le_mul_right q (by decide))
    ·
      exact (OriginalBand2R2Labels hq f seed (by change 5523450≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced (fun x hx => (show (27000:ℤ)≤27000 by decide).trans (gap x hx))).trans (Nat.mul_le_mul_right q (by decide))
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
theorem band2OriginalScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5516281 : f.WF≤5516281
  ·
    exact OriginalBand2R0Scalar f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5516281; omega) ncap S Az deg onF many agree forced (fun x hx => (show (27000:ℤ)≤27000 by decide).trans (gap x hx))
  ·
    by_cases split5523449 : f.WF≤5523449
    ·
      exact OriginalBand2R1Scalar f lift seed (by change 5516282≤f.WF; omega) (by change f.WF≤5523449; omega) ncap S Az deg onF many agree forced (fun x hx => (show (27000:ℤ)≤27000 by decide).trans (gap x hx))
    ·
      exact OriginalBand2R2Scalar f lift seed (by change 5523450≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S Az deg onF many agree forced (fun x hx => (show (27000:ℤ)≤27000 by decide).trans (gap x hx))
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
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
theorem band1RaisedLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5454042)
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
  by_cases split5451257 : f.WF≤5451257
  ·
    exact (OriginalBand1R0Labels hq f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5451257; omega) ncap S P Az deg onF many agree bad forced (fun x hx => (show (20972:ℤ)≤21272 by decide).trans (gap x hx))).trans (Nat.mul_le_mul_right q (by decide))
  ·
    exact (RaisedBand1R1Labels hq f seed (by change 5451258≤f.WF; omega) (by change f.WF≤5454042; omega) ncap S P Az deg onF many agree bad forced (fun x hx => (show (21272:ℤ)≤21272 by decide).trans (gap x hx))).trans (Nat.mul_le_mul_right q (by decide))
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
theorem band1RaisedScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5454042)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 21272 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5451257 : f.WF≤5451257
  ·
    exact OriginalBand1R0Scalar f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5451257; omega) ncap S Az deg onF many agree forced (fun x hx => (show (20972:ℤ)≤21272 by decide).trans (gap x hx))
  ·
    exact RaisedBand1R1Scalar f lift seed (by change 5451258≤f.WF; omega) (by change f.WF≤5454042; omega) ncap S Az deg onF many agree forced (fun x hx => (show (21272:ℤ)≤21272 by decide).trans (gap x hx))
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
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
theorem band2RaisedLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5872020)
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
  by_cases split5516281 : f.WF≤5516281
  ·
    exact (OriginalBand2R0Labels hq f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5516281; omega) ncap S P Az deg onF many agree bad forced (fun x hx => (show (27000:ℤ)≤27500 by decide).trans (gap x hx))).trans (Nat.mul_le_mul_right q (by decide))
  ·
    by_cases split5523449 : f.WF≤5523449
    ·
      exact (RaisedBand2R1Labels hq f seed (by change 5516282≤f.WF; omega) (by change f.WF≤5523449; omega) ncap S P Az deg onF many agree bad forced (fun x hx => (show (27500:ℤ)≤27500 by decide).trans (gap x hx))).trans (Nat.mul_le_mul_right q (by decide))
    ·
      exact (OriginalBand2R2Labels hq f seed (by change 5523450≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced (fun x hx => (show (27000:ℤ)≤27500 by decide).trans (gap x hx))).trans (Nat.mul_le_mul_right q (by decide))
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
theorem band2RaisedScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27500 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5516281 : f.WF≤5516281
  ·
    exact OriginalBand2R0Scalar f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5516281; omega) ncap S Az deg onF many agree forced (fun x hx => (show (27000:ℤ)≤27500 by decide).trans (gap x hx))
  ·
    by_cases split5523449 : f.WF≤5523449
    ·
      exact RaisedBand2R1Scalar f lift seed (by change 5516282≤f.WF; omega) (by change f.WF≤5523449; omega) ncap S Az deg onF many agree forced (fun x hx => (show (27500:ℤ)≤27500 by decide).trans (gap x hx))
    ·
      exact OriginalBand2R2Scalar f lift seed (by change 5523450≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S Az deg onF many agree forced (fun x hx => (show (27000:ℤ)≤27500 by decide).trans (gap x hx))
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
