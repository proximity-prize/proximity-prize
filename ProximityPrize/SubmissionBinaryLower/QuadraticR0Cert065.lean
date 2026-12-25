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
theorem b0_000:check U0 [] 4 0 0=true:=by decide +kernel
theorem b0_001:check U0 [low5] 3 0 0=true:=by decide +kernel
theorem b0_002:check U0 [(sq low5)] 4 0 0=true:=by decide +kernel
theorem b0_003:check U0 [low5,(sq low5)] 3 0 0=true:=by decide +kernel
theorem b0_004:check U0 [(sq (sq low5))] 4 0 0=true:=by decide +kernel
theorem b0_010:check U0 [lower65] 3 0 0=true:=by decide +kernel
theorem b0_012:check U0 [lower65,(sq low5)] 3 0 0=true:=by decide +kernel
theorem b0_014:check U0 [lower65,(sq (sq low5))] 3 0 0=true:=by decide +kernel
theorem b0_020:check U0 [(sq lower65)] 3 0 0=true:=by decide +kernel
theorem b0_022:check U0 [(sq lower65),(sq low5)] 3 0 0=true:=by decide +kernel
theorem b0_024:check U0 [(sq lower65),(sq (sq low5))] 3 0 0=true:=by decide +kernel

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
