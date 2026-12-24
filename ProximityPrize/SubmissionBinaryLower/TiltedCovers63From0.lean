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
def plan0_0:Plan:=⟨(8388598/1048575),(136105007/16777200),2,5,6,6,7,8,0,124002861,8506563,857714602,10000000000,45098571428800,(6391711681511/719503157205401600),⟨908482143,153125000,295982143,0,771093750,1791940529,0,17857143⟩⟩
theorem plan0_0_valid:Valid plan0_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_0_cover:Covers 6 6 7 8 0 (8388598/1048575) (136105007/16777200):=
  cover_leaf plan0_0 plan0_0_valid (by unfold Priced;decide +kernel)
def plan0_1:Plan:=⟨(136105007/16777200),(22998741/2796200),2,9,6,6,7,8,0,147412691,8624528,740575780,10000000000,61612857254400,(264765052303/17749714036326400),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_1_valid:Valid plan0_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_1_cover:Covers 6 6 7 8 0 (136105007/16777200) (22998741/2796200):=
  cover_leaf plan0_1 plan0_1_valid (by unfold Priced;decide +kernel)
def plan0_2_L:Plan:=⟨(22998741/2796200),(25261121/3050400),2,9,6,6,7,8,0,147294725,8683511,738335001,10000000000,61612857254400,(926436766997/61936028960686080),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_2_L_valid:Valid plan0_2_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_2_L_cover:Covers 6 6 7 8 0 (22998741/2796200) (25261121/3050400):=
  cover_leaf plan0_2_L plan0_2_L_valid (by unfold Priced;decide +kernel)
def plan0_2_R:Plan:=⟨(25261121/3050400),(27975977/3355440),2,9,6,6,7,8,0,147176761,8742493,738335001,10000000000,61612857254400,(463097927509/30968014480343040),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_2_R_valid:Valid plan0_2_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_2_R_cover:Covers 6 6 7 8 0 (25261121/3050400) (27975977/3355440):=
  cover_leaf plan0_2_R plan0_2_R_valid (by unfold Priced;decide +kernel)
theorem plan0_2_cover:Covers 6 6 7 8 0 (22998741/2796200) (27975977/3355440):=
  join plan0_2_L_cover plan0_2_R_cover
def plan0_3L:Plan:=⟨(27975977/3355440),(93882403/11184800),2,9,6,6,7,8,0,147058795,8801476,738335001,10000000000,61612857254400,(1851909877909/123872057921372160),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_3L_valid:Valid plan0_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_3L_cover:Covers 6 6 7 8 0 (27975977/3355440) (93882403/11184800):=
  cover_leaf plan0_3L plan0_3L_valid (by unfold Priced;decide +kernel)
def plan0_3R:Plan:=⟨(93882403/11184800),(35441831/4194300),2,9,6,6,7,8,0,146940831,8860458,738335001,10000000000,61612857254400,(1851428053951/123872057921372160),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem plan0_3R_valid:Valid plan0_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_3R_cover:Covers 6 6 7 8 0 (93882403/11184800) (35441831/4194300):=
  cover_leaf plan0_3R plan0_3R_valid (by unfold Priced;decide +kernel)
theorem plan0_3_cover:Covers 6 6 7 8 0 (27975977/3355440) (35441831/4194300):=
  join plan0_3L_cover plan0_3R_cover
def plan0_4L:Plan:=⟨(35441831/4194300),(285422087/33554400),2,9,6,6,7,8,0,146822865,8919441,736107740,10000000000,61612857369600,(7230258679/482415568486400),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_4L_valid:Valid plan0_4L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_4L_cover:Covers 6 6 7 8 0 (35441831/4194300) (285422087/33554400):=
  cover_leaf plan0_4L plan0_4L_valid (by unfold Priced;decide +kernel)
def plan0_4R:Plan:=⟨(285422087/33554400),(47884921/5592400),2,9,6,6,7,8,0,146704901,8978423,736107740,10000000000,61612857369600,(36967713236651/2469967710650368000),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_4R_valid:Valid plan0_4R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_4R_cover:Covers 6 6 7 8 0 (285422087/33554400) (47884921/5592400):=
  cover_leaf plan0_4R plan0_4R_valid (by unfold Priced;decide +kernel)
theorem plan0_4_cover:Covers 6 6 7 8 0 (35441831/4194300) (47884921/5592400):=
  join plan0_4L_cover plan0_4R_cover
def plan0_5L:Plan:=⟨(47884921/5592400),(57839393/6710880),2,9,6,6,7,8,0,146586935,9037406,736107740,10000000000,61612857369600,(7391643843001/493993542130073600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_5L_valid:Valid plan0_5L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_5L_cover:Covers 6 6 7 8 0 (47884921/5592400) (57839393/6710880):=
  cover_leaf plan0_5L plan0_5L_valid (by unfold Priced;decide +kernel)
def plan0_5R:Plan:=⟨(57839393/6710880),(72771101/8388600),2,9,6,6,7,8,0,146468971,9096388,736107740,10000000000,61612857369600,(36948725354321/2469967710650368000),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_5R_valid:Valid plan0_5R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_5R_cover:Covers 6 6 7 8 0 (57839393/6710880) (72771101/8388600):=
  cover_leaf plan0_5R plan0_5R_valid (by unfold Priced;decide +kernel)
theorem plan0_5_cover:Covers 6 6 7 8 0 (47884921/5592400) (72771101/8388600):=
  join plan0_5L_cover plan0_5R_cover
def plan0_6L:Plan:=⟨(72771101/8388600),(97657281/11184800),2,9,6,6,7,8,0,146351005,9155371,736107740,10000000000,61612857369600,(5492822503/367281443962880),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_6L_valid:Valid plan0_6L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_6L_cover:Covers 6 6 7 8 0 (72771101/8388600) (97657281/11184800):=
  cover_leaf plan0_6L plan0_6L_valid (by unfold Priced;decide +kernel)
def plan0_6R:Plan:=⟨(97657281/11184800),(147429641/16777200),2,9,6,6,7,8,0,146233041,9214353,733893876,10000000000,61612857369600,(36929737471991/2462539215745843200),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_6R_valid:Valid plan0_6R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_6R_cover:Covers 6 6 7 8 0 (97657281/11184800) (147429641/16777200):=
  cover_leaf plan0_6R plan0_6R_valid (by unfold Priced;decide +kernel)
theorem plan0_6_cover:Covers 6 6 7 8 0 (72771101/8388600) (147429641/16777200):=
  join plan0_6L_cover plan0_6R_cover
def plan0_7L:Plan:=⟨(147429641/16777200),(296746721/33554400),2,9,6,6,7,8,0,146115075,9273336,733893876,10000000000,61612857369600,(7384048690069/492507843149168640),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_7L_valid:Valid plan0_7L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_7L_cover:Covers 6 6 7 8 0 (147429641/16777200) (296746721/33554400):=
  cover_leaf plan0_7L plan0_7L_valid (by unfold Priced;decide +kernel)
def plan0_7R:Plan:=⟨(296746721/33554400),(89/10),2,9,6,6,7,8,0,145997111,9332318,733893876,10000000000,61612857369600,(36910749589661/2462539215745843200),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem plan0_7R_valid:Valid plan0_7R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan0_7R_cover:Covers 6 6 7 8 0 (296746721/33554400) (89/10):=
  cover_leaf plan0_7R plan0_7R_valid (by unfold Priced;decide +kernel)
theorem plan0_7_cover:Covers 6 6 7 8 0 (147429641/16777200) (89/10):=
  join plan0_7L_cover plan0_7R_cover
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):=(join (join (join plan0_0_cover plan0_1_cover) (join plan0_2_cover plan0_3_cover)) (join (join plan0_4_cover plan0_5_cover) (join plan0_6_cover plan0_7_cover)))
end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
