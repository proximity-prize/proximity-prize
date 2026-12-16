import ProximityPrize.SubmissionBinaryLower.GradedTailInterpolation6407
import ProximityPrize.SubmissionBinaryLower.QuarticMinorDensity6407
import ProximityPrize.SubmissionBinaryLower.HardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.P64Frobenius
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407LabelAlphabet

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree B6402HardFactor
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407LabelFibre B6407GradedTailInterpolation
open B6402FibreSlice
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def exceptions {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=2 ∧ exceptional f i

noncomputable def forced {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=3

noncomputable def charge {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  (exceptions f).card+3*(forced f).card

end ProximityPrize.SubmissionBinaryLower.B6407LabelAlphabet
