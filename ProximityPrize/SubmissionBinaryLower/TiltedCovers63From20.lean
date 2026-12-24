import ProximityPrize.SubmissionBinaryLower.TiltedBasis63
set_option Elab.async false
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
def coverX20:Plan:=⟨(7340023/1048575),(71/10),2,4,4,4,6,7,0,120214781,7444883,905453923,10000000000,40571818225600,(11621360140623/1519099604421836800),⟨0,0,0,0,756250000,1768773654,236647727,33806818⟩⟩
theorem coverX20_valid:Valid coverX20:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX20_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=
  cover_leaf coverX20 coverX20_valid (by unfold Priced;decide +kernel)
def coverX21_part1:Plan:=⟨(11534323/1048575),(185681633/16777200),2,9,8,6,10,11,0,141451541,11605103,714552553,100000000000,633567647539200,(9089537802629/599410126251622400),⟨5742647058,0,1435661765,0,4177419355,22488220727,0,130514706⟩⟩
theorem coverX21_part1_valid:Valid coverX21_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part1_cover:Covers 8 6 10 11 0 (11534323/1048575) (185681633/16777200):=
  cover_leaf coverX21_part1 coverX21_part1_valid (by unfold Priced;decide +kernel)
def coverX21_part2:Plan:=⟨(185681633/16777200),(31135683/2796200),2,13,8,6,10,11,0,164955743,11675882,631357341,100000000000,829402941657600,(50423886448349/2118483696628531200),⟨8977941176,0,2244485295,0,0,2244485295,0,204044118⟩⟩
theorem coverX21_part2_valid:Valid coverX21_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part2_cover:Covers 8 6 10 11 0 (185681633/16777200) (31135683/2796200):=
  cover_leaf coverX21_part2 coverX21_part2_valid (by unfold Priced;decide +kernel)
def coverX21_part3:Plan:=⟨(31135683/2796200),(187946563/16777200),2,13,8,6,10,11,0,164814185,11746661,631357341,100000000000,829402941657600,(12602329554779/529620924157132800),⟨8977941176,0,2244485295,0,0,2244485295,0,204044118⟩⟩
theorem coverX21_part3_valid:Valid coverX21_part3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part3_cover:Covers 8 6 10 11 0 (31135683/2796200) (187946563/16777200):=
  cover_leaf coverX21_part3 coverX21_part3_valid (by unfold Priced;decide +kernel)
def coverX21_part4:Plan:=⟨(187946563/16777200),(47269757/4194300),2,13,8,6,10,11,0,164672627,11817440,629728027,100000000000,829402941657600,(50394749989883/2113016626046566400),⟨8977941176,0,2244485295,0,0,2244485295,0,204044118⟩⟩
theorem coverX21_part4_valid:Valid coverX21_part4:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part4_cover:Covers 8 6 10 11 0 (187946563/16777200) (47269757/4194300):=
  cover_leaf coverX21_part4 coverX21_part4_valid (by unfold Priced;decide +kernel)
def coverX21_part5:Plan:=⟨(47269757/4194300),(63403831/5592400),2,13,8,6,10,11,0,164531069,11888219,629728027,100000000000,829402941657600,(6290950994733/264127078255820800),⟨8977941176,0,2244485295,0,0,2244485295,0,204044118⟩⟩
theorem coverX21_part5_valid:Valid coverX21_part5:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part5_cover:Covers 8 6 10 11 0 (47269757/4194300) (63403831/5592400):=
  cover_leaf coverX21_part5 coverX21_part5_valid (by unfold Priced;decide +kernel)
def coverX21_part6:Plan:=⟨(63403831/5592400),(95671979/8388600),2,13,8,6,10,11,0,164389511,11958998,629728027,10000000000,83082009801600,(12578305213023/528254156511641600),⟨1094822304,30729167,235294118,0,0,204564951,0,18596814⟩⟩
theorem coverX21_part6_valid:Valid coverX21_part6:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part6_cover:Covers 8 6 10 11 0 (63403831/5592400) (95671979/8388600):=
  cover_leaf coverX21_part6 coverX21_part6_valid (by unfold Priced;decide +kernel)
def coverX21_part7:Plan:=⟨(95671979/8388600),(192476423/16777200),2,13,8,6,10,11,0,164247953,12029777,628107101,10000000000,83082009801600,(628735421829/26344721261527040),⟨1094822304,30729167,235294118,0,0,204564951,0,18596814⟩⟩
theorem coverX21_part7_valid:Valid coverX21_part7:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part7_cover:Covers 8 6 10 11 0 (95671979/8388600) (192476423/16777200):=
  cover_leaf coverX21_part7 coverX21_part7_valid (by unfold Priced;decide +kernel)
def coverX21_part8:Plan:=⟨(192476423/16777200),(577/50),2,13,8,6,10,11,0,164106395,12100556,628107101,10000000000,83082009801600,(12571111660137/526894425230540800),⟨1094822304,30729167,235294118,0,0,204564951,0,18596814⟩⟩
theorem coverX21_part8_valid:Valid coverX21_part8:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX21_part8_cover:Covers 8 6 10 11 0 (192476423/16777200) (577/50):=
  cover_leaf coverX21_part8 coverX21_part8_valid (by unfold Priced;decide +kernel)
theorem coverX21_cover:Covers 8 6 10 11 0 (11534323/1048575) (577/50):=
  (join (join (join (join (join (join (join coverX21_part1_cover coverX21_part2_cover) coverX21_part3_cover) coverX21_part4_cover) coverX21_part5_cover) coverX21_part6_cover) coverX21_part7_cover) coverX21_part8_cover)
def coverX22:Plan:=⟨(13631473/1048575),(13116/1000),2,7,10,8,12,13,0,125332647,13753110,747380475,10000000000,55240476216000,(14998777685707/1253896366325760000),⟨1393601190,153125000,156994048,0,978846154,1959245554,0,297619⟩⟩
theorem coverX22_valid:Valid coverX22:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX22_cover:Covers 10 8 12 13 0 (13631473/1048575) (13116/1000):=
  cover_leaf coverX22 coverX22_valid (by unfold Priced;decide +kernel)
def coverX23:Plan:=⟨(25/2),(63/5),2,13,10,10,11,12,1,161883417,13212045,621705990,10000000000,82792576032000,(24979135547209/1043049568272384000),⟨535227273,59469697,59469697,0,0,172443182,0,14370265⟩⟩
theorem coverX23_valid:Valid coverX23:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem coverX23_cover:Covers 10 10 11 12 1 (25/2) (63/5):=
  cover_leaf coverX23 coverX23_valid (by unfold Priced;decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
