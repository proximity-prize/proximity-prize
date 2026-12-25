/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G21P00

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
open B6401Params
open B6401ContactKerD B6407IntSmallCerts
open B6410WeightedQuadratic (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open B6407WeightedQuadratic (Model)
open B6410WeightedQuadratic (A mult mult_le)
open B6407HybridP64 (BadOn6407)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def slice22_0can:Plan:=⟨(13631473/1048575),(66/5),2,7,10,8,12,13,0,125115687,13841190,744405213,100000000000,552404762201600,(7249187962699/1248904705002700800),⟨13936011905,1531250000,1569940476,0,9788461538,19535331857,0,2976190⟩⟩
theorem slice22_0can_valid:Valid slice22_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice22_0can_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):=
  cover_leaf slice22_0can slice22_0can_valid (by unfold Priced;decide +kernel)
theorem coverX22_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):=slice22_0can_cover

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
