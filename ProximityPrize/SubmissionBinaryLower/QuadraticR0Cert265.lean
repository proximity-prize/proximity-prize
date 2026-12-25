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
theorem b0_104:check U0 [upper65,(sq (sq low5))] 3 0 0=true:=by decide +kernel
theorem b0_110:check U0 [upper65,lower65] 3 0 0=true:=by decide +kernel
theorem b0_112:check U0 [upper65,lower65,(sq low5)] 3 0 0=true:=by decide +kernel

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
