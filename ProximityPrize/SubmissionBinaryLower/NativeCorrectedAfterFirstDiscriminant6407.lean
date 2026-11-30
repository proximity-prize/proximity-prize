import ProximityPrize.SubmissionBinaryLower.NativeCorrectedRegions6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedFamily6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaRegularPurePayment6407
import ProximityPrize.SubmissionBinaryLower.NativePureRegularDispatch6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquarePhysical
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralTzero6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaDiscriminantPhysical
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6402HardFactor B6407Table4Common B6407NativePlace
open B6407HybridP64 (BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open BetaKernel.Table.NonzeroFields B6407BetaMarked

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The actual second alpha layer, including the cross and companion identities. -/
def NativeSecondAlphaWitness {D : KerD45Data} (s : KerD45Syzygy D) (R T : FractionRing K[X]) : Prop :=
  ∃ p Q r : K[X], Q≠0 ∧ p^2=(D.gj 2*D.gj 0).derivative ∧
    Q^2=(D.gj 2*D.gj 1).derivative ∧ r^2=(D.gj 1*D.gj 0).derivative ∧
    ∃ A : NativeAlphaData s p Q R T, Squarefree A.Y ∧
      ∃ B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q,
        A.discriminant=0 ∧
        (let W := A.layer.num*B.den+B.num*A.layer.den
         let gg := alphaG (C A.gamma) A.nu B.num B.den
         let Y₁ := alphaY (C A.eta) B.num B.den
         let Φz := planeMap B.den*R+planeMap gg*T
         A.P=B.next*(planeMap W)^2 ∧ Squarefree Y₁ ∧
           Φz^4+(planeMap (C A.gamma))^4*planeMap Y₁*T^4=
             (planeMap B.den)^4*(R^4+planeMap Ndom*T^4))





end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
