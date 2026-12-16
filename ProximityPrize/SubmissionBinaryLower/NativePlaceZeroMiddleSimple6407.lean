import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6401FactorBound B6402HardFactor
open B6407Table4Common B6407Table4Common.KerD45Data B6407NativeLabelAssembly
open B6407ExteriorNative B6407ExteriorHasse B6407ZeroMiddle B6407P0Profile
open B6407ScaledShearPullback ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "j" => (algebraMap K L)
local notation (priority := high) "X" => Polynomial.X















end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
