/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G02P00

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
def slice3_0can:Plan:=⟨(9437173/1048575),(25515321/2796200),2,5,6,6,8,9,0,121841895,9568246,845035487,10000000000,45189999995200,(3083990949747/708867144653209600),⟨0,0,0,0,830113636,1883493230,150000000,16666667⟩⟩
theorem slice3_0can_valid:Valid slice3_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice3_0can_cover:Covers 6 6 8 9 0 (9437173/1048575) (25515321/2796200):=
  cover_leaf slice3_0can slice3_0can_valid (by unfold Priced;decide +kernel)
def slice3_1can:Plan:=⟨(25515321/2796200),(38797271/4194300),2,7,6,6,8,9,0,133399431,9699318,782641155,100000000000,531500000228800,(477355401409/82065873174528000),⟨0,0,0,0,4852500000,4852500000,1875000000,208333333⟩⟩
theorem slice3_1can_valid:Valid slice3_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice3_1can_cover:Covers 6 6 8 9 0 (25515321/2796200) (38797271/4194300):=
  cover_leaf slice3_1can slice3_1can_valid (by unfold Priced;decide +kernel)
def slice3_2can:Plan:=⟨(38797271/4194300),(78643121/8388600),2,9,6,6,8,9,0,144956965,9830391,728827210,10000000000,61750000016000,(9320537987809/1222769152884736000),⟨0,0,0,0,235535714,235535714,225000000,25000000⟩⟩
theorem slice3_2can_valid:Valid slice3_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice3_2can_cover:Covers 6 6 8 9 0 (38797271/4194300) (78643121/8388600):=
  cover_leaf slice3_2can slice3_2can_valid (by unfold Priced;decide +kernel)
def slice3_3can:Plan:=⟨(78643121/8388600),(19/2),2,10,6,6,8,9,0,150604661,9961463,703586414,10000000000,66290000334400,(1022973877991/118042212423434240),⟨0,0,0,0,123397436,123397436,243750000,27083333⟩⟩
theorem slice3_3can_valid:Valid slice3_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice3_3can_cover:Covers 6 6 8 9 0 (78643121/8388600) (19/2):=
  cover_leaf slice3_3can slice3_3can_valid (by unfold Priced;decide +kernel)
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):=(join (join slice3_0can_cover slice3_1can_cover) (join slice3_2can_cover slice3_3can_cover))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
