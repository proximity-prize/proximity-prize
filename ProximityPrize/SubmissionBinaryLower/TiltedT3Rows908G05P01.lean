/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G05P00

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
def slice5_12can:Plan:=⟨(348756017/33554400),(465497359/44739200),2,12,8,4,9,10,0,160527077,10910095,654476971,10000000000,77817142854400,(24301092940469/2196060301898547200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_12can_valid:Valid slice5_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_12can_cover:Covers 8 4 9 10 0 (348756017/33554400) (465497359/44739200):=
  cover_leaf slice5_12can slice5_12can_valid (by unfold Priced;decide +kernel)
def slice5_13can:Plan:=⟨(465497359/44739200),(698980043/67108800),2,12,8,4,9,10,0,160504139,10921564,654476971,10000000000,77817142854400,(1214942605789/109803015094927360),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_13can_valid:Valid slice5_13can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_13can_cover:Covers 8 4 9 10 0 (465497359/44739200) (698980043/67108800):=
  cover_leaf slice5_13can slice5_13can_valid (by unfold Priced;decide +kernel)
def slice5_14can:Plan:=⟨(698980043/67108800),(279885619/26843520),2,12,8,4,9,10,0,160481203,10933032,654476971,10000000000,77817142854400,(3037076435809/274507537737318400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_14can_valid:Valid slice5_14can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_14can_cover:Covers 8 4 9 10 0 (698980043/67108800) (279885619/26843520):=
  cover_leaf slice5_14can slice5_14can_valid (by unfold Priced;decide +kernel)
def slice5_15can:Plan:=⟨(279885619/26843520),(58370671/5592400),2,12,8,4,9,10,0,160458265,10944501,654476971,10000000000,77817142854400,(24294370661783/2196060301898547200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_15can_valid:Valid slice5_15can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_15can_cover:Covers 8 4 9 10 0 (279885619/26843520) (58370671/5592400):=
  cover_leaf slice5_15can slice5_15can_valid (by unfold Priced;decide +kernel)
def slice5_16can:Plan:=⟨(58370671/5592400),(1402364113/134217600),2,12,8,4,9,10,0,160435327,10955970,654476971,10000000000,77817142854400,(12146064918547/1098030150949273600),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_16can_valid:Valid slice5_16can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_16can_cover:Covers 8 4 9 10 0 (58370671/5592400) (1402364113/134217600):=
  cover_leaf slice5_16can slice5_16can_valid (by unfold Priced;decide +kernel)
def slice5_17can:Plan:=⟨(1402364113/134217600),(63810551/6100800),2,12,8,4,9,10,0,160412389,10967439,654476971,10000000000,77817142854400,(9044747437/819425485783040),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_17can_valid:Valid slice5_17can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_17can_cover:Covers 8 4 9 10 0 (1402364113/134217600) (63810551/6100800):=
  cover_leaf slice5_17can slice5_17can_valid (by unfold Priced;decide +kernel)
def slice5_18can:Plan:=⟨(63810551/6100800),(468433377/44739200),2,12,8,4,9,10,0,160389451,10978908,654476971,100000000000,778171428568000,(47339279099/4289180277145600),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_18can_valid:Valid slice5_18can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_18can_cover:Covers 8 4 9 10 0 (63810551/6100800) (468433377/44739200):=
  cover_leaf slice5_18can slice5_18can_valid (by unfold Priced;decide +kernel)
def slice5_19can:Plan:=⟨(468433377/44739200),(70338407/6710880),2,12,8,4,9,10,0,160366513,10990377,654476971,100000000000,778171428568000,(3029437333277/274507537737318400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_19can_valid:Valid slice5_19can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_19can_cover:Covers 8 4 9 10 0 (468433377/44739200) (70338407/6710880):=
  cover_leaf slice5_19can slice5_19can_valid (by unfold Priced;decide +kernel)
def slice5_20can:Plan:=⟨(70338407/6710880),(1408236149/134217600),2,12,8,4,9,10,0,160343577,11001845,654476971,100000000000,778171428568000,(3029160828329/274507537737318400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_20can_valid:Valid slice5_20can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_20can_cover:Covers 8 4 9 10 0 (70338407/6710880) (1408236149/134217600):=
  cover_leaf slice5_20can slice5_20can_valid (by unfold Priced;decide +kernel)
def slice5_21can:Plan:=⟨(1408236149/134217600),(234950693/22369600),2,12,8,4,9,10,0,160320639,11013314,654476971,100000000000,778171428568000,(302888429927/27450753773731840),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_21can_valid:Valid slice5_21can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_21can_cover:Covers 8 4 9 10 0 (1408236149/134217600) (234950693/22369600):=
  cover_leaf slice5_21can slice5_21can_valid (by unfold Priced;decide +kernel)
def slice5_22can:Plan:=⟨(234950693/22369600),(1411172167/134217600),2,12,8,4,9,10,0,160297701,11024783,654476971,100000000000,778171428568000,(3028607770211/274507537737318400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_22can_valid:Valid slice5_22can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_22can_cover:Covers 8 4 9 10 0 (234950693/22369600) (1411172167/134217600):=
  cover_leaf slice5_22can slice5_22can_valid (by unfold Priced;decide +kernel)
def slice5_23can:Plan:=⟨(1411172167/134217600),(88290011/8388600),2,13,8,4,9,10,0,166184603,11036252,634051137,10000000000,82954285715200,(3307118703697/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_23can_valid:Valid slice5_23can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_23can_cover:Covers 8 4 9 10 0 (1411172167/134217600) (88290011/8388600):=
  cover_leaf slice5_23can slice5_23can_valid (by unfold Priced;decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
