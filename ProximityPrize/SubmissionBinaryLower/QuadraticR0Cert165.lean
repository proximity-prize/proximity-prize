import ProximityPrize.SubmissionBinaryLower.QuadraticR0Code65
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
open B6444Field
open Polynomial hiding leval
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
noncomputable section
set_option linter.unusedSimpArgs false
local notation "K" => BinaryIRSProfile.Field
local notation "φ" => (algebraMap BF64 K)
theorem b0_100:check U0 [upper65] 3 0 0=true:=by decide +kernel
theorem b0_101:check U0 [upper65,low5] 3 0 0=true:=by decide +kernel
theorem b0_102:check U0 [upper65,(sq low5)] 3 0 0=true:=by decide +kernel
theorem b0_103:check U0 [upper65,low5,(sq low5)] 3 0 0=true:=by decide +kernel

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
