import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart5
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024
namespace ProximityPrize.SubmissionBinaryLower
namespace B6407Table4K
open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
namespace KerD45KData
variable {D:KerD45Data} {S:KerD45Syzygy D} (K:KerD45KData S)
end KerD45KData
end B6407Table4K
end ProximityPrize.SubmissionBinaryLower
