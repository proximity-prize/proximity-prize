/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G14P00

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
def slice15_0can:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,6,9,10,1,119744745,10616821,833479435,10000000000,46198749987200,(6082655279867/1398346451255296000),⟨1253515625,153125000,213671875,0,1178125000,1822555730,0,6054688⟩⟩
theorem slice15_0can_valid:Valid slice15_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_0can_cover:Covers 8 6 9 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf slice15_0can slice15_0can_valid (by unfold Priced;decide +kernel)
def slice15_1can:Plan:=⟨(28311521/2796200),(34183541/3355440),2,5,8,6,9,10,1,119613673,10682357,833479435,10000000000,46198749987200,(5173720381/1190082086174720),⟨1253515625,153125000,213671875,0,1238671875,1238671875,0,6054688⟩⟩
theorem slice15_1can_valid:Valid slice15_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_1can_cover:Covers 8 6 9 10 1 (28311521/2796200) (34183541/3355440):=
  cover_leaf slice15_1can slice15_1can_valid (by unfold Priced;decide +kernel)
def slice15_2can:Plan:=⟨(34183541/3355440),(114294663/11184800),2,5,8,6,9,10,1,119548137,10715125,833479435,10000000000,46198749987200,(6077354531579/1398346451255296000),⟨1253515625,153125000,213671875,0,1238671875,1238671875,0,6054688⟩⟩
theorem slice15_2can_valid:Valid slice15_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_2can_cover:Covers 8 6 9 10 1 (34183541/3355440) (114294663/11184800):=
  cover_leaf slice15_2can slice15_2can_valid (by unfold Priced;decide +kernel)
def slice15_3can:Plan:=⟨(114294663/11184800),(42991571/4194300),2,7,8,6,9,10,1,131302281,10747893,772718595,100000000000,543037500000000,(3767455954769/648203338776576000),⟨13707031250,1531250000,2527343750,0,7712002841,7712002841,0,99609375⟩⟩
theorem slice15_3can_valid:Valid slice15_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_3can_cover:Covers 8 6 9 10 1 (114294663/11184800) (42991571/4194300):=
  cover_leaf slice15_3can slice15_3can_valid (by unfold Priced;decide +kernel)
def slice15_4can:Plan:=⟨(42991571/4194300),(344981147/33554400),2,11,8,6,9,10,1,154876105,10780661,676262639,10000000000,72433750240000,(22217712197581/2269160873446604800),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem slice15_4can_valid:Valid slice15_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_4can_cover:Covers 8 6 9 10 1 (42991571/4194300) (344981147/33554400):=
  cover_leaf slice15_4can slice15_4can_valid (by unfold Priced;decide +kernel)
def slice15_5can:Plan:=⟨(344981147/33554400),(57671621/5592400),2,11,8,6,9,10,1,154810569,10813429,676262639,10000000000,72433750240000,(4442361336617/453832174689320960),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem slice15_5can_valid:Valid slice15_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_5can_cover:Covers 8 6 9 10 1 (344981147/33554400) (57671621/5592400):=
  cover_leaf slice15_5can slice15_5can_valid (by unfold Priced;decide +kernel)
def slice15_6can:Plan:=⟨(57671621/5592400),(69415661/6710880),2,11,8,6,9,10,1,154745031,10846198,676262639,100000000000,724337500000000,(22205900988367/2269160873446604800),⟨16050781250,1531250000,3308593750,0,3549665179,3549665179,0,177734375⟩⟩
theorem slice15_6can_valid:Valid slice15_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_6can_cover:Covers 8 6 9 10 1 (57671621/5592400) (69415661/6710880):=
  cover_leaf slice15_6can slice15_6can_valid (by unfold Priced;decide +kernel)
def slice15_7can:Plan:=⟨(69415661/6710880),(87031721/8388600),2,11,8,6,9,10,1,154679495,10878966,674391924,100000000000,724337500000000,(22199995473871/2262883795520716800),⟨16050781250,1531250000,3308593750,0,3549665179,3549665179,0,177734375⟩⟩
theorem slice15_7can_valid:Valid slice15_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_7can_cover:Covers 8 6 9 10 1 (69415661/6710880) (87031721/8388600):=
  cover_leaf slice15_7can slice15_7can_valid (by unfold Priced;decide +kernel)
def slice15_8can:Plan:=⟨(87031721/8388600),(116391821/11184800),2,12,8,6,9,10,1,160523799,10911734,654476971,100000000000,773662500025600,(2430077271101/219606030189854720),⟨16636718750,1531250000,3503906250,0,2687144886,2687144886,0,197265625⟩⟩
theorem slice15_8can_valid:Valid slice15_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_8can_cover:Covers 8 6 9 10 1 (87031721/8388600) (116391821/11184800):=
  cover_leaf slice15_8can slice15_8can_valid (by unfold Priced;decide +kernel)
def slice15_9can:Plan:=⟨(116391821/11184800),(175112021/16777200),2,12,8,6,9,10,1,160458263,10944502,654476971,100000000000,773662500025600,(12147185233201/1098030150949273600),⟨16636718750,1531250000,3503906250,0,2687144886,2687144886,0,197265625⟩⟩
theorem slice15_9can_valid:Valid slice15_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_9can_cover:Covers 8 6 9 10 1 (116391821/11184800) (175112021/16777200):=
  cover_leaf slice15_9can slice15_9can_valid (by unfold Priced;decide +kernel)
def slice15_10can:Plan:=⟨(175112021/16777200),(351440393/33554400),2,11,8,6,9,10,1,154472401,10982513,674391924,10000000000,72433750240000,(22181334026437/2262883795520716800),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem slice15_10can_valid:Valid slice15_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_10can_cover:Covers 8 6 9 10 1 (175112021/16777200) (351440393/33554400):=
  cover_leaf slice15_10can slice15_10can_valid (by unfold Priced;decide +kernel)
def slice15_11can:Plan:=⟨(351440393/33554400),(1051/100),2,11,8,6,9,10,1,154396379,11020524,674391924,10000000000,72433750240000,(4434896721599/452576759104143360),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem slice15_11can_valid:Valid slice15_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice15_11can_cover:Covers 8 6 9 10 1 (351440393/33554400) (1051/100):=
  cover_leaf slice15_11can slice15_11can_valid (by unfold Priced;decide +kernel)
theorem cover15:Covers 8 6 9 10 1 (10485748/1048575) (1051/100):=(join (join (join slice15_0can_cover (join slice15_1can_cover slice15_2can_cover)) (join slice15_3can_cover (join slice15_4can_cover slice15_5can_cover))) (join (join slice15_6can_cover (join slice15_7can_cover slice15_8can_cover)) (join slice15_9can_cover (join slice15_10can_cover slice15_11can_cover))))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
