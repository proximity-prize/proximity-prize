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
def plan5_0_part1:Plan:=⟨(10485748/1048575),(169239977/16777200),2,9,8,4,9,10,0,143506749,10577499,723021347,10000000000,63365714355200,(4574125916833/303257132780748800),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_0_part1_valid:Valid plan5_0_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_0_part1_cover:Covers 8 4 9 10 0 (10485748/1048575) (169239977/16777200):=
  cover_leaf plan5_0_part1 plan5_0_part1_valid (by unfold Priced;decide +kernel)
def plan5_0_part2:Plan:=⟨(169239977/16777200),(28451331/2796200),2,9,8,4,9,10,0,143323247,10669250,723021347,10000000000,63365714355200,(2286179350411/151628566390374400),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_0_part2_valid:Valid plan5_0_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_0_part2_cover:Covers 8 4 9 10 0 (169239977/16777200) (28451331/2796200):=
  cover_leaf plan5_0_part2 plan5_0_part2_valid (by unfold Priced;decide +kernel)
theorem plan5_0_cover:Covers 8 4 9 10 0 (10485748/1048575) (28451331/2796200):=
  (join plan5_0_part1_cover plan5_0_part2_cover)
def plan5_1L:Plan:=⟨(28451331/2796200),(31171271/3050400),2,9,8,4,9,10,0,143231497,10715125,723021347,10000000000,63365714355200,(4571475102447/303257132780748800),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_1L_valid:Valid plan5_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_1L_cover:Covers 8 4 9 10 0 (28451331/2796200) (31171271/3050400):=
  cover_leaf plan5_1L plan5_1L_valid (by unfold Priced;decide +kernel)
def plan5_1R:Plan:=⟨(31171271/3050400),(34435199/3355440),2,9,8,4,9,10,0,143139747,10761000,720885384,10000000000,63365714355200,(571323938009/37795155620659200),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_1R_valid:Valid plan5_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_1R_cover:Covers 8 4 9 10 0 (31171271/3050400) (34435199/3355440):=
  cover_leaf plan5_1R plan5_1R_valid (by unfold Priced;decide +kernel)
theorem plan5_1_cover:Covers 8 4 9 10 0 (28451331/2796200) (34435199/3355440):=
  join plan5_1L_cover plan5_1R_cover
def plan5_2L:Plan:=⟨(34435199/3355440),(115273333/11184800),2,9,8,4,9,10,0,143047997,10806875,720885384,10000000000,63365714355200,(4569707905697/302361244965273600),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem plan5_2L_valid:Valid plan5_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_2L_cover:Covers 8 4 9 10 0 (34435199/3355440) (115273333/11184800):=
  cover_leaf plan5_2L plan5_2L_valid (by unfold Priced;decide +kernel)
def plan5_2R:Plan:=⟨(115273333/11184800),(43411001/4194300),2,13,8,4,9,10,0,166602005,10852751,636296266,100000000000,829542857624000,(1266198973763/53376399473377280),⟨23107142857,1531250001,4008928572,0,0,2477678572,0,247767858⟩⟩
theorem plan5_2R_valid:Valid plan5_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_2R_cover:Covers 8 4 9 10 0 (115273333/11184800) (43411001/4194300):=
  cover_leaf plan5_2R plan5_2R_valid (by unfold Priced;decide +kernel)
theorem plan5_2_cover:Covers 8 4 9 10 0 (34435199/3355440) (43411001/4194300):=
  join plan5_2L_cover plan5_2R_cover
def plan5_3L:Plan:=⟨(43411001/4194300),(348756017/33554400),2,12,8,4,9,10,0,160598815,10898626,655086278,10000000000,77817142854400,(23434387869147/1099052398464204800),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_3L_valid:Valid plan5_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_3L_cover:Covers 8 4 9 10 0 (43411001/4194300) (348756017/33554400):=
  cover_leaf plan5_3L plan5_3L_valid (by unfold Priced;decide +kernel)
def plan5_3RLo63:Plan:=⟨(348756017/33554400),(698980043/67108800),2,12,8,4,9,10,0,160552939,10921564,655086278,10000000000,77817142854400,(11716073522229/549526199232102400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_3RLo63_valid:Valid plan5_3RLo63:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_3RLo63_cover:Covers 8 4 9 10 0 (348756017/33554400) (698980043/67108800):=
  cover_leaf plan5_3RLo63 plan5_3RLo63_valid (by unfold Priced;decide +kernel)
def plan5_3RHi63:Plan:=⟨(698980043/67108800),(58370671/5592400),2,12,8,4,9,10,0,160507065,10944501,655086278,10000000000,77817142854400,(46859812634919/2198104796928409600),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_3RHi63_valid:Valid plan5_3RHi63:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_3RHi63_cover:Covers 8 4 9 10 0 (698980043/67108800) (58370671/5592400):=
  cover_leaf plan5_3RHi63 plan5_3RHi63_valid (by unfold Priced;decide +kernel)
theorem plan5_3R_cover:Covers 8 4 9 10 0 (348756017/33554400) (58370671/5592400):=
  join plan5_3RLo63_cover plan5_3RHi63_cover
theorem plan5_3_cover:Covers 8 4 9 10 0 (43411001/4194300) (58370671/5592400):=
  join plan5_3L_cover plan5_3R_cover
def plan5_4990_L:Plan:=⟨(58370671/5592400),(63810551/6100800),2,11,8,4,9,10,0,154549749,10967439,675019805,10000000000,72840000000000,(43220026874529/2264990614552576000),⟨2087500000,153125000,356250000,0,380357143,380357143,0,20312500⟩⟩
theorem plan5_4990_L_valid:Valid plan5_4990_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4990_L_cover:Covers 8 4 9 10 0 (58370671/5592400) (63810551/6100800):=
  cover_leaf plan5_4990_L plan5_4990_L_valid (by unfold Priced;decide +kernel)
def plan5_4990_R:Plan:=⟨(63810551/6100800),(70338407/6710880),2,11,8,4,9,10,0,154503873,10990377,675019805,10000000000,72840000000000,(43215892942293/2264990614552576000),⟨2087500000,153125000,356250000,0,380357143,380357143,0,20312500⟩⟩
theorem plan5_4990_R_valid:Valid plan5_4990_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4990_R_cover:Covers 8 4 9 10 0 (63810551/6100800) (70338407/6710880):=
  cover_leaf plan5_4990_R plan5_4990_R_valid (by unfold Priced;decide +kernel)
theorem plan5_4990_cover:Covers 8 4 9 10 0 (58370671/5592400) (70338407/6710880):=
  join plan5_4990_L_cover plan5_4990_R_cover
def plan5_4991_part1:Plan:=⟨(70338407/6710880),(234950693/22369600),2,12,8,4,9,10,0,160369439,11013314,655086278,10000000000,77817142854400,(9168584549/430663165542400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_4991_part1_valid:Valid plan5_4991_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4991_part1_cover:Covers 8 4 9 10 0 (70338407/6710880) (234950693/22369600):=
  cover_leaf plan5_4991_part1 plan5_4991_part1_valid (by unfold Priced;decide +kernel)
def plan5_4991_part2:Plan:=⟨(234950693/22369600),(88290011/8388600),2,12,8,4,9,10,0,160323563,11036252,655086278,10000000000,77817142854400,(365562742759/17172693726003200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_4991_part2_valid:Valid plan5_4991_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_4991_part2_cover:Covers 8 4 9 10 0 (234950693/22369600) (88290011/8388600):=
  cover_leaf plan5_4991_part2 plan5_4991_part2_valid (by unfold Priced;decide +kernel)
theorem plan5_4991_cover:Covers 8 4 9 10 0 (70338407/6710880) (88290011/8388600):=
  (join plan5_4991_part1_cover plan5_4991_part2_cover)
theorem plan5_4_cover:Covers 8 4 9 10 0 (58370671/5592400) (88290011/8388600):=
 join plan5_4990_cover plan5_4991_cover
def plan5_5990_L:Plan:=⟨(88290011/8388600),(707788097/67108800),2,12,8,4,9,10,0,160277687,11059190,653332361,10000000000,77817142854400,(2924225413013/137013726753587200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_5990_L_valid:Valid plan5_5990_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5990_L_cover:Covers 8 4 9 10 0 (88290011/8388600) (707788097/67108800):=
  cover_leaf plan5_5990_L plan5_5990_L_valid (by unfold Priced;decide +kernel)
def plan5_5990_R:Plan:=⟨(707788097/67108800),(118209351/11184800),2,12,8,4,9,10,0,160231813,11082127,653332361,10000000000,77817142854400,(5847897792019/274027453507174400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_5990_R_valid:Valid plan5_5990_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5990_R_cover:Covers 8 4 9 10 0 (707788097/67108800) (118209351/11184800):=
  cover_leaf plan5_5990_R plan5_5990_R_valid (by unfold Priced;decide +kernel)
theorem plan5_5990_cover:Covers 8 4 9 10 0 (88290011/8388600) (118209351/11184800):=
  join plan5_5990_L_cover plan5_5990_R_cover
def plan5_5991L:Plan:=⟨(118209351/11184800),(142144823/13421760),2,12,8,4,9,10,0,160185937,11105065,653332361,10000000000,77817142854400,(531576793991/24911586682470400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_5991L_valid:Valid plan5_5991L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5991L_cover:Covers 8 4 9 10 0 (118209351/11184800) (142144823/13421760):=
  cover_leaf plan5_5991L plan5_5991L_valid (by unfold Priced;decide +kernel)
def plan5_5991R:Plan:=⟨(142144823/13421760),(178048031/16777200),2,12,8,4,9,10,0,160140063,11128002,653332361,10000000000,77817142854400,(2923395849947/137013726753587200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_5991R_valid:Valid plan5_5991R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_5991R_cover:Covers 8 4 9 10 0 (142144823/13421760) (178048031/16777200):=
  cover_leaf plan5_5991R plan5_5991R_valid (by unfold Priced;decide +kernel)
theorem plan5_5991_cover:Covers 8 4 9 10 0 (118209351/11184800) (178048031/16777200):=
  join plan5_5991L_cover plan5_5991R_cover
theorem plan5_5_cover:Covers 8 4 9 10 0 (88290011/8388600) (178048031/16777200):=
 join plan5_5990_cover plan5_5991_cover
def plan5_6aL:Plan:=⟨(178048031/16777200),(237886711/22369600),2,12,8,4,9,10,0,160094187,11150940,653332361,10000000000,77817142854400,(365389915111/17126715844198400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_6aL_valid:Valid plan5_6aL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6aL_cover:Covers 8 4 9 10 0 (178048031/16777200) (237886711/22369600):=
  cover_leaf plan5_6aL plan5_6aL_valid (by unfold Priced;decide +kernel)
def plan5_6aR:Plan:=⟨(237886711/22369600),(357564071/33554400),2,12,8,4,9,10,0,160048311,11173878,653332361,10000000000,77817142854400,(2922842791829/137013726753587200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_6aR_valid:Valid plan5_6aR:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6aR_cover:Covers 8 4 9 10 0 (237886711/22369600) (357564071/33554400):=
  cover_leaf plan5_6aR plan5_6aR_valid (by unfold Priced;decide +kernel)
theorem plan5_6a_cover:Covers 8 4 9 10 0 (178048031/16777200) (357564071/33554400):=
  join plan5_6aL_cover plan5_6aR_cover
def plan5_6bL:Plan:=⟨(357564071/33554400),(716596151/67108800),2,12,8,4,9,10,0,160002437,11196815,653332361,10000000000,77817142854400,(5845132549651/274027453507174400),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem plan5_6bL_valid:Valid plan5_6bL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6bL_cover:Covers 8 4 9 10 0 (357564071/33554400) (716596151/67108800):=
  cover_leaf plan5_6bL plan5_6bL_valid (by unfold Priced;decide +kernel)
def plan5_6bR:Plan:=⟨(716596151/67108800),(107/10),2,13,8,4,9,10,0,165868001,11219753,634641394,100000000000,829542857624000,(252857085067/10647515749679104),⟨23107142857,1531250001,4008928572,0,0,2477678572,0,247767858⟩⟩
theorem plan5_6bR_valid:Valid plan5_6bR:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan5_6bR_cover:Covers 8 4 9 10 0 (716596151/67108800) (107/10):=
  cover_leaf plan5_6bR plan5_6bR_valid (by unfold Priced;decide +kernel)
theorem plan5_6b_cover:Covers 8 4 9 10 0 (357564071/33554400) (107/10):=
  join plan5_6bL_cover plan5_6bR_cover
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):=(join (join plan5_0_cover (join plan5_1_cover plan5_2_cover)) (join (join plan5_3_cover plan5_4_cover) (join plan5_5_cover (join plan5_6a_cover plan5_6b_cover))))
end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
