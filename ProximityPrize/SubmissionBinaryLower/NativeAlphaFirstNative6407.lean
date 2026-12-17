import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPlaneOrders6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstDeep6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPlaneOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstScalar6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open B6407ExteriorNative ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3400
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
