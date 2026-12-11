import ProximityPrize.SubmissionBinaryLower.OrderCap
import ProximityPrize.SubmissionBinaryLower.Binary6407FarkasVerifier
import ProximityPrize.SubmissionBinaryLower.B6401FactorBound
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HardFactorResidual
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402HardFactor B6402PrimarySystem B6402MixedDegree
open B6407HybridP64 (A BadOn6407 linePow)
open B6401FactorBound (G_val)

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The residual low-height, low-gap original-label interface. -/
def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I → K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1902 → mixed q f.F<106*q →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,G_val f.WF f.k (Az z)<22000) →
      S.card≤q*6000000000000000000

end ProximityPrize.SubmissionBinaryLower.B6407HardFactorResidual
