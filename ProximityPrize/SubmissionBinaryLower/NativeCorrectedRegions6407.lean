import ProximityPrize.SubmissionBinaryLower.H16TotalDecision6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableEndpoints
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSupportSingle
import ProximityPrize.SubmissionBinaryLower.BetaKernelAll
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6402HardFactor B6407Table4Common
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open BetaKernel.Table.NonzeroFields
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The actual field geometry and selected supported rows of the native nonzero branch. -/
def NonzeroSupportedRealization {D : KerD45Data} (s : KerD45Syzygy D) : Prop :=
  ∃ (G : BetaKernel.Table.NonzeroFields.Geometry s)
    (x : BetaKernel.NonzeroP0.Assignment) (i : Fin 66),
    SupportSingle.SupportedRegion i (BetaKernel.Table.withTableA s (withFieldA G x))

/-- Native row realization in one of the corrected zero-P₀ models. -/
def CorrectedBetaRealization : Prop :=
  ∃ (m : BetaKernel.Model) (i : Fin 14) (x : ℕ → ℚ), x 0 = 1 ∧ BetaKernel.Satisfies m i x




end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
