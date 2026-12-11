import ProximityPrize.SubmissionBinaryLower.OrderCap
import ProximityPrize.SubmissionBinaryLower.Binary6407FarkasVerifier
import ProximityPrize.SubmissionBinaryLower.B6401FactorBound
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HardScalarResidual
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402HardFactor B6402PrimarySystem B6402SeedCoordinates B6402MixedDegree
open B6407HybridP64 (A linePow)
open B6401FactorBound (cLiftZ G_val)

open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def fits (u : I → K) (P : K[X]) : Finset I :=
  Finset.univ.filter fun i => P.eval (BinaryIRSProfile.domain i)=u i

def RemainingScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,evalContact F₀ P=0) →
      (∀ P∈S,G_val f.WF f.k (fits u P)<22000) → S.card≤91680

def RemainingScalarOnAt (cap : ℕ) (accept : (I → K) → K[X] → Prop) : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,evalContact F₀ P=0) →
      (∀ P∈S,G_val f.WF f.k (fits u P)<22000) → (∀ P∈S,accept u P) → S.card≤cap

abbrev RemainingScalarOn (accept : (I → K) → K[X] → Prop) : Prop :=
  RemainingScalarOnAt 91680 accept

end ProximityPrize.SubmissionBinaryLower.B6407HardScalarResidual
