import ProximityPrize.SubmissionBinaryLower.PackOfBetaSmall42
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBeta6407

-- Source unit BetaKernelJ0PoleLedger.lean
section UnitOfBetaKernelJ0PoleLedger
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
















end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end UnitOfBetaKernelJ0PoleLedger

-- Source unit BetaKernelPositiveThree6407.lean
section UnitOfBetaKernelPositiveThree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6407NativePlace B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5400

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : Fld[X]}



open scoped Classical

/-- At an order-three native site the leading spatial root is simple
and the actual rational beta factor has a zero. -/
theorem native_positive_at_three (data : NativeFlatBetaData s p q r)
    (G : PlaceInputs D p q r) (i : I) (h : D.k i=3)
    (primitive : D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    nodeLeading D i=1 ∧ 0< nodeROrder data i := by
  obtain ⟨gamma,g4,form⟩ := data.rootK_form
  have gn : gamma≠0 := fun z => locator_structure.2.1 (by rw [←g4,z,zero_pow (by decide)])
  have ge : planeMap (C gamma)≠0 := fun z => C_ne_zero.mpr gn
    (IsFractionRing.injective Fld[X] E (by simpa [planeMap] using z))
  have e := beta_order_three_rational_row i h primitive G.middle p q r data.rootK
    (planeMap (C gamma)*data.R) data.rootK_ne (mul_ne_zero ge data.R_ne)
    G.pSquare G.qSquare G.rSquare data.determinant form
  obtain ⟨a,_,rho⟩ := e
  change 0< ord (BinaryIRSProfile.domain i) (planeMap (C gamma)*data.R) at rho
  rw [ord_mul _ ge data.R_ne,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero,zero_add] at rho
  rw [ord_algebraMap] at a
  exact ⟨a,rho⟩





end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end UnitOfBetaKernelPositiveThree6407
