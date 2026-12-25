/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Core908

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
def slice0_0can:Plan:=⟨(8388598/1048575),(136105007/16777200),2,5,6,6,7,8,0,123965261,8506563,856916489,10000000000,45098571428800,(625711395931/143766730299146240),⟨908482143,153125000,295982143,0,771093750,1791940529,0,17857143⟩⟩
theorem slice0_0can_valid:Valid slice0_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_0can_cover:Covers 6 6 7 8 0 (8388598/1048575) (136105007/16777200):=
  cover_leaf slice0_0can slice0_0can_valid (by unfold Priced;decide +kernel)
def slice0_1can:Plan:=⟨(136105007/16777200),(274097453/33554400),2,9,6,6,7,8,0,147486655,8565546,739886815,100000000000,616128571424000,(4731842973067/620662045540352000),⟨2142857143,0,2142857143,0,4432787698,4432787698,0,267857143⟩⟩
theorem slice0_1can_valid:Valid slice0_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_1can_cover:Covers 6 6 7 8 0 (136105007/16777200) (274097453/33554400):=
  cover_leaf slice0_1can slice0_1can_valid (by unfold Priced;decide +kernel)
def slice0_2can:Plan:=⟨(274097453/33554400),(22998741/2796200),2,9,6,6,7,8,0,147368691,8624528,739886815,100000000000,616128571424000,(4729433853277/620662045540352000),⟨2142857143,0,2142857143,0,4432787698,4432787698,0,267857143⟩⟩
theorem slice0_2can_valid:Valid slice0_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_2can_cover:Covers 6 6 7 8 0 (274097453/33554400) (22998741/2796200):=
  cover_leaf slice0_2can slice0_2can_valid (by unfold Priced;decide +kernel)
def slice0_3can:Plan:=⟨(22998741/2796200),(25261121/3050400),2,9,6,6,7,8,0,147250725,8683511,737648124,10000000000,61612857254400,(2363512346321/309392047708569600),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem slice0_3can_valid:Valid slice0_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_3can_cover:Covers 6 6 7 8 0 (22998741/2796200) (25261121/3050400):=
  cover_leaf slice0_3can slice0_3can_valid (by unfold Priced;decide +kernel)
def slice0_4can:Plan:=⟨(25261121/3050400),(27975977/3355440),2,9,6,6,7,8,0,147132761,8742493,737648124,10000000000,61612857254400,(1181153893213/154696023854284800),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem slice0_4can_valid:Valid slice0_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_4can_cover:Covers 6 6 7 8 0 (25261121/3050400) (27975977/3355440):=
  cover_leaf slice0_4can slice0_4can_valid (by unfold Priced;decide +kernel)
def slice0_5can:Plan:=⟨(27975977/3355440),(93882403/11184800),2,9,6,6,7,8,0,147014795,8801476,737648124,10000000000,61612857254400,(4722206412217/618784095417139200),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem slice0_5can_valid:Valid slice0_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_5can_cover:Covers 6 6 7 8 0 (27975977/3355440) (93882403/11184800):=
  cover_leaf slice0_5can slice0_5can_valid (by unfold Priced;decide +kernel)
def slice0_6can:Plan:=⟨(93882403/11184800),(35441831/4194300),2,9,6,6,7,8,0,146896831,8860458,737648124,10000000000,61612857254400,(4719797292427/618784095417139200),⟨214285714,0,214285714,0,443278770,443278770,0,26785714⟩⟩
theorem slice0_6can_valid:Valid slice0_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_6can_cover:Covers 6 6 7 8 0 (93882403/11184800) (35441831/4194300):=
  cover_leaf slice0_6can slice0_6can_valid (by unfold Priced;decide +kernel)
def slice0_7can:Plan:=⟨(35441831/4194300),(285422087/33554400),2,9,6,6,7,8,0,146778865,8919441,735422938,10000000000,61612857369600,(18827888384023/2467669896436121600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_7can_valid:Valid slice0_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_7can_cover:Covers 6 6 7 8 0 (35441831/4194300) (285422087/33554400):=
  cover_leaf slice0_7can slice0_7can_valid (by unfold Priced;decide +kernel)
def slice0_8can:Plan:=⟨(285422087/33554400),(47884921/5592400),2,9,6,6,7,8,0,146660901,8978423,735422938,10000000000,61612857369600,(18818394523339/2467669896436121600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_8can_valid:Valid slice0_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_8can_cover:Covers 6 6 7 8 0 (285422087/33554400) (47884921/5592400):=
  cover_leaf slice0_8can slice0_8can_valid (by unfold Priced;decide +kernel)
def slice0_9can:Plan:=⟨(47884921/5592400),(57839393/6710880),2,9,6,6,7,8,0,146542935,9037406,735422938,10000000000,61612857369600,(18808900501693/2467669896436121600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_9can_valid:Valid slice0_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_9can_cover:Covers 6 6 7 8 0 (47884921/5592400) (57839393/6710880):=
  cover_leaf slice0_9can slice0_9can_valid (by unfold Priced;decide +kernel)
def slice0_10can:Plan:=⟨(57839393/6710880),(72771101/8388600),2,9,6,6,7,8,0,146424971,9096388,735422938,10000000000,61612857369600,(18799406641009/2467669896436121600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_10can_valid:Valid slice0_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_10can_cover:Covers 6 6 7 8 0 (57839393/6710880) (72771101/8388600):=
  cover_leaf slice0_10can slice0_10can_valid (by unfold Priced;decide +kernel)
def slice0_11can:Plan:=⟨(72771101/8388600),(97657281/11184800),2,9,6,6,7,8,0,146307005,9155371,735422938,10000000000,61612857369600,(18789912619363/2467669896436121600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_11can_valid:Valid slice0_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_11can_cover:Covers 6 6 7 8 0 (72771101/8388600) (97657281/11184800):=
  cover_leaf slice0_11can slice0_11can_valid (by unfold Priced;decide +kernel)
def slice0_12can:Plan:=⟨(97657281/11184800),(147429641/16777200),2,9,6,6,7,8,0,146189041,9214353,733211138,10000000000,61612857369600,(18780418758679/2460248327166361600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_12can_valid:Valid slice0_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_12can_cover:Covers 6 6 7 8 0 (97657281/11184800) (147429641/16777200):=
  cover_leaf slice0_12can slice0_12can_valid (by unfold Priced;decide +kernel)
def slice0_13can:Plan:=⟨(147429641/16777200),(296746721/33554400),2,9,6,6,7,8,0,146071075,9273336,733211138,10000000000,61612857369600,(18770924737033/2460248327166361600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_13can_valid:Valid slice0_13can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_13can_cover:Covers 6 6 7 8 0 (147429641/16777200) (296746721/33554400):=
  cover_leaf slice0_13can slice0_13can_valid (by unfold Priced;decide +kernel)
def slice0_14can:Plan:=⟨(296746721/33554400),(89/10),2,9,6,6,7,8,0,145953111,9332318,733211138,10000000000,61612857369600,(18761430876349/2460248327166361600),⟨0,0,0,0,228993056,443278770,0,26785714⟩⟩
theorem slice0_14can_valid:Valid slice0_14can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice0_14can_cover:Covers 6 6 7 8 0 (296746721/33554400) (89/10):=
  cover_leaf slice0_14can slice0_14can_valid (by unfold Priced;decide +kernel)
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):=(join (join (join slice0_0can_cover (join slice0_1can_cover slice0_2can_cover)) (join (join slice0_3can_cover slice0_4can_cover) (join slice0_5can_cover slice0_6can_cover))) (join (join (join slice0_7can_cover slice0_8can_cover) (join slice0_9can_cover slice0_10can_cover)) (join (join slice0_11can_cover slice0_12can_cover) (join slice0_13can_cover slice0_14can_cover))))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
