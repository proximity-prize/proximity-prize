import ProximityPrize.SubmissionBinaryLower.QuadraticR1Code65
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
theorem b1_000:check U1 [] 4 0 0=true:=by decide +kernel
theorem b1_001:check U1 [low5] 3 0 0=true:=by decide +kernel
theorem b1_002:check U1 [(sq low5)] 4 0 0=true:=by decide +kernel
theorem b1_003:check U1 [low5,(sq low5)] 3 0 0=true:=by decide +kernel
theorem b1_004:check U1 [(sq (sq low5))] 4 0 0=true:=by decide +kernel
theorem b1_010:check U1 [lower65] 3 0 0=true:=by decide +kernel
theorem b1_012:check U1 [lower65,(sq low5)] 3 0 0=true:=by decide +kernel
theorem b1_020:check U1 [(sq lower65)] 3 0 0=true:=by decide +kernel
theorem b1_022:check U1 [(sq lower65),(sq low5)] 3 0 0=true:=by decide +kernel
theorem b1_100:check U1 [upper65] 3 0 0=true:=by decide +kernel
theorem b1_101:check U1 [upper65,low5] 3 0 0=true:=by decide +kernel

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
