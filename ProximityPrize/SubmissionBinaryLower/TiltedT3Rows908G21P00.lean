/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G20P00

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
def slice21_0can:Plan:=⟨(11534323/1048575),(185681633/16777200),2,8,8,6,10,11,0,135497701,11605103,739886815,100000000000,588608823529600,(16514585429707/2482648182161408000),⟨4933823529,0,1233455882,0,5506944444,21655584470,0,112132353⟩⟩
theorem slice21_0can_valid:Valid slice21_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_0can_cover:Covers 8 6 10 11 0 (11534323/1048575) (185681633/16777200):=
  cover_leaf slice21_0can slice21_0can_valid (by unfold Priced;decide +kernel)
def slice21_1can:Plan:=⟨(185681633/16777200),(31135683/2796200),2,8,8,6,10,11,0,135356143,11675882,737648124,100000000000,588608823529600,(257887318951/38674005963571200),⟨4933823529,0,1233455882,0,5506944444,6740400327,0,112132353⟩⟩
theorem slice21_1can_valid:Valid slice21_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_1can_cover:Covers 8 6 10 11 0 (185681633/16777200) (31135683/2796200):=
  cover_leaf slice21_1can slice21_1can_valid (by unfold Priced;decide +kernel)
def slice21_2can:Plan:=⟨(31135683/2796200),(187946563/16777200),2,8,8,6,10,11,0,135214585,11746661,737648124,100000000000,588608823529600,(42864035859/6445667660595200),⟨4933823529,0,1233455882,0,6740400327,6740400327,0,112132353⟩⟩
theorem slice21_2can_valid:Valid slice21_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_2can_cover:Covers 8 6 10 11 0 (31135683/2796200) (187946563/16777200):=
  cover_leaf slice21_2can slice21_2can_valid (by unfold Priced;decide +kernel)
def slice21_3can:Plan:=⟨(187946563/16777200),(125675197/11184800),2,9,8,6,10,11,0,141053647,11782050,713887837,100000000000,633567647056000,(4545655582759/598852522056089600),⟨5742647059,0,1435661765,0,5613081120,5613081120,0,130514706⟩⟩
theorem slice21_3can_valid:Valid slice21_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_3can_cover:Covers 8 6 10 11 0 (187946563/16777200) (125675197/11184800):=
  cover_leaf slice21_3can slice21_3can_valid (by unfold Priced;decide +kernel)
def slice21_4can:Plan:=⟨(125675197/11184800),(47269757/4194300),2,9,8,6,10,11,0,140982867,11817440,711803490,100000000000,633567647056000,(4544332492219/597104045064192000),⟨5742647059,0,1435661765,0,5613081120,5613081120,0,130514706⟩⟩
theorem slice21_4can_valid:Valid slice21_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_4can_cover:Covers 8 6 10 11 0 (125675197/11184800) (47269757/4194300):=
  cover_leaf slice21_4can slice21_4can_valid (by unfold Priced;decide +kernel)
def slice21_5can:Plan:=⟨(47269757/4194300),(379290521/33554400),2,11,8,6,10,11,0,152731769,11852829,668841367,100000000000,728285294115200,(4387026232221/448851843355770880),⟨7360294118,0,1840073529,0,3657381222,3657381222,0,167279412⟩⟩
theorem slice21_5can_valid:Valid slice21_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_5can_cover:Covers 8 6 10 11 0 (47269757/4194300) (379290521/33554400):=
  cover_leaf slice21_5can slice21_5can_valid (by unfold Priced;decide +kernel)
def slice21_6can:Plan:=⟨(379290521/33554400),(63403831/5592400),2,11,8,6,10,11,0,152660989,11888219,668841367,100000000000,728285294115200,(4385785423431/448851843355770880),⟨7360294118,0,1840073529,0,3657381222,3657381222,0,167279412⟩⟩
theorem slice21_6can_valid:Valid slice21_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_6can_cover:Covers 8 6 10 11 0 (379290521/33554400) (63403831/5592400):=
  cover_leaf slice21_6can slice21_6can_valid (by unfold Priced;decide +kernel)
def slice21_7can:Plan:=⟨(63403831/5592400),(381555451/33554400),2,13,8,6,10,11,0,164409891,11923608,629142348,100000000000,829402941174400,(2180650792719/175920951119052800),⟨8977941176,0,2244485294,0,2244485294,2244485294,0,204044118⟩⟩
theorem slice21_7can_valid:Valid slice21_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_7can_cover:Covers 8 6 10 11 0 (63403831/5592400) (381555451/33554400):=
  cover_leaf slice21_7can slice21_7can_valid (by unfold Priced;decide +kernel)
def slice21_8can:Plan:=⟨(381555451/33554400),(95671979/8388600),2,13,8,6,10,11,0,164339111,11958998,629142348,100000000000,829402941174400,(2180051321509/175920951119052800),⟨8977941176,0,2244485294,0,2244485294,2244485294,0,204044118⟩⟩
theorem slice21_8can_valid:Valid slice21_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_8can_cover:Covers 8 6 10 11 0 (381555451/33554400) (95671979/8388600):=
  cover_leaf slice21_8can slice21_8can_valid (by unfold Priced;decide +kernel)
def slice21_9can:Plan:=⟨(95671979/8388600),(127940127/11184800),2,13,8,6,10,11,0,164268333,11994387,629142348,100000000000,830820098166400,(1089725933619/87960475559526400),⟨10948223039,307291667,2352941176,0,2045649510,2045649510,0,185968137⟩⟩
theorem slice21_9can_valid:Valid slice21_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_9can_cover:Covers 8 6 10 11 0 (95671979/8388600) (127940127/11184800):=
  cover_leaf slice21_9can slice21_9can_valid (by unfold Priced;decide +kernel)
def slice21_10can:Plan:=⟨(127940127/11184800),(192476423/16777200),2,13,8,6,10,11,0,164197553,12029777,629142348,100000000000,830820098166400,(544713099007/43980237779763200),⟨10948223039,307291667,2352941176,0,2045649510,2045649510,0,185968137⟩⟩
theorem slice21_10can_valid:Valid slice21_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_10can_cover:Covers 8 6 10 11 0 (127940127/11184800) (192476423/16777200):=
  cover_leaf slice21_10can slice21_10can_valid (by unfold Priced;decide +kernel)
def slice21_11can:Plan:=⟨(192476423/16777200),(386085311/33554400),2,13,8,6,10,11,0,164126775,12065166,627522932,100000000000,830820098166400,(6534758825271/526404388755865600),⟨10948223039,307291667,2352941176,0,2045649510,2045649510,0,185968137⟩⟩
theorem slice21_11can_valid:Valid slice21_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_11can_cover:Covers 8 6 10 11 0 (192476423/16777200) (386085311/33554400):=
  cover_leaf slice21_11can slice21_11can_valid (by unfold Priced;decide +kernel)
def slice21_12can:Plan:=⟨(386085311/33554400),(577/50),2,13,8,6,10,11,0,164055995,12100556,627522932,100000000000,830820098166400,(6532960411641/526404388755865600),⟨10948223039,307291667,2352941176,0,2045649510,2045649510,0,185968137⟩⟩
theorem slice21_12can_valid:Valid slice21_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice21_12can_cover:Covers 8 6 10 11 0 (386085311/33554400) (577/50):=
  cover_leaf slice21_12can slice21_12can_valid (by unfold Priced;decide +kernel)
theorem coverX21_cover:Covers 8 6 10 11 0 (11534323/1048575) (577/50):=(join (join (join slice21_0can_cover (join slice21_1can_cover slice21_2can_cover)) (join slice21_3can_cover (join slice21_4can_cover slice21_5can_cover))) (join (join slice21_6can_cover (join slice21_7can_cover slice21_8can_cover)) (join (join slice21_9can_cover slice21_10can_cover) (join slice21_11can_cover slice21_12can_cover))))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
