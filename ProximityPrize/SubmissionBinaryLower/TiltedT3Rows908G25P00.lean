/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G24P00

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
def slice25_0can:Plan:=⟨(8388598/1048575),(8430542/1048575),2,6,6,2,7,8,0,130027143,8430542,825017707,100000000000,496300000000000,(699201115763/138415002741637120),⟨16796875000,828125000,3640625000,0,18763826890,18763826890,0,351562500⟩⟩
theorem slice25_0can_valid:Valid slice25_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice25_0can_cover:Covers 6 2 7 8 0 (8388598/1048575) (8430542/1048575):=
  cover_leaf slice25_0can slice25_0can_valid (by unfold Priced;decide +kernel)
def slice25_1can:Plan:=⟨(8430542/1048575),(202/25),2,6,6,2,7,8,0,129943255,8472486,825017707,100000000000,496300000000000,(13946236618217/2768300054832742400),⟨16796875000,828125000,3640625000,0,5348011364,8160511364,0,351562500⟩⟩
theorem slice25_1can_valid:Valid slice25_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice25_1can_cover:Covers 6 2 7 8 0 (8430542/1048575) (202/25):=
  cover_leaf slice25_1can slice25_1can_valid (by unfold Priced;decide +kernel)
theorem coverX25_cover:Covers 6 2 7 8 0 (8388598/1048575) (202/25):=(join slice25_0can_cover slice25_1can_cover)

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
