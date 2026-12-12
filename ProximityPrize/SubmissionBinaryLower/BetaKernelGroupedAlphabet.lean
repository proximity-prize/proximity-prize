import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.LabelAlphabet6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GroupedAlphabet

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6402MixedDegree B6402HardFactor B6407NativeLabelAssembly
open B6407HybridP64 (A linePow eval_linePow)
open B6407GroupedTail B6407LabelFibre
open B6407GradedTailBox (InBox)
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def twiceCharge {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2*(B6407LabelAlphabet.exceptions f).card + (B6407BetaMarked.finiteOnes f).card +
    6*(B6407LabelAlphabet.forced f).card

end ProximityPrize.SubmissionBinaryLower.B6407GroupedAlphabet
