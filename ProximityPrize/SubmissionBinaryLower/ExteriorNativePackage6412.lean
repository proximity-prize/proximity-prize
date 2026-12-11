import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridAffine6407
import ProximityPrize.SubmissionBinaryLower.ExteriorNativeCapture6412
import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401QuotInterp B6401Params B6401ContactKerD B6402HardFactor B6407NativeLabelAssembly B6407ZeroMiddleHybrid
set_option autoImplicit false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The same spatial divisor pays both the expanded interpolation and the cleaned ticket. -/
def NativeExteriorPackage6412 {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (den : K[X][X]) (S : Finset K) (P : K → K[X]) {z : K} {Az : Finset I}
    (d : NativeAt f z (P z) Az) : Prop :=
  ∃ rho : K[X], rho≠0 ∧ (∀ i : I,rho.eval (BinaryIRSProfile.domain i)≠0) ∧
    (tax d.D≤rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+
      (d.D.W_F-wY+1-B6407P0Profile.fitLoad d.D)) ∧
    ∃ bad : Finset K, bad.card≤10000000000000000*q ∧
      (∀ t∈S,t∉bad → IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t))) ∧
      ∀ tag, NativeExteriorFactor641112 (selectedPlan12 tag) f den rho

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
