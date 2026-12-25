/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G01P00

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
def slice2_0can:Plan:=⟨(10485748/1048575),(458227191/44739200),1,7,8,8,9,10,1,124757733,10739700,805926370,100000000000,474133333376000,(2924225183087/676060039479296000),⟨28229166667,2864583333,11041666667,0,10832226256,7082226256,0,442708333⟩⟩
theorem slice2_0can_valid:Valid slice2_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_0can_cover:Covers 8 8 9 10 1 (10485748/1048575) (458227191/44739200):=
  cover_leaf slice2_0can slice2_0can_valid (by unfold Priced;decide +kernel)
def slice2_1can:Plan:=⟨(458227191/44739200),(111274759/10737408),2,11,8,8,9,10,1,154704075,10866676,676262639,10000000000,72117777849600,(22202210402251/2269160873446604800),⟨1920138889,216319444,622222222,0,583134921,335218254,0,15798611⟩⟩
theorem slice2_1can_valid:Valid slice2_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_1can_cover:Covers 8 8 9 10 1 (458227191/44739200) (111274759/10737408):=
  cover_leaf slice2_1can slice2_1can_valid (by unfold Priced;decide +kernel)
def slice2_2can:Plan:=⟨(111274759/10737408),(1865414593/178956800),2,11,8,8,9,10,1,154577099,10930164,674391924,10000000000,71456111584000,(4438153693583/452576759104143360),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_2can_valid:Valid slice2_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_2can_cover:Covers 8 8 9 10 1 (111274759/10737408) (1865414593/178956800):=
  cover_leaf slice2_2can slice2_2can_valid (by unfold Priced;decide +kernel)
def slice2_3can:Plan:=⟨(1865414593/178956800),(22696571/2164800),2,11,8,8,9,10,1,154450123,10993652,674391924,10000000000,71456111584000,(22179326533579/2262883795520716800),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_3can_valid:Valid slice2_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_3can_cover:Covers 8 8 9 10 1 (1865414593/178956800) (22696571/2164800):=
  cover_leaf slice2_3can slice2_3can_valid (by unfold Priced;decide +kernel)
def slice2_4can:Plan:=⟨(22696571/2164800),(5661255437/536870400),2,11,8,8,9,10,1,154323147,11057140,674391924,10000000000,71456111584000,(22167884599243/2262883795520716800),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_4can_valid:Valid slice2_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_4can_cover:Covers 8 8 9 10 1 (22696571/2164800) (5661255437/536870400):=
  cover_leaf slice2_4can slice2_4can_valid (by unfold Priced;decide +kernel)
def slice2_5can:Plan:=⟨(5661255437/536870400),(23145371/2182400),2,11,8,8,9,10,1,154196171,11120628,674391924,10000000000,71456111584000,(22156442664907/2262883795520716800),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_5can_valid:Valid slice2_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_5can_cover:Covers 8 8 9 10 1 (5661255437/536870400) (23145371/2182400):=
  cover_leaf slice2_5can slice2_5can_valid (by unfold Priced;decide +kernel)
def slice2_6can:Plan:=⟨(23145371/2182400),(1145253419/107374080),2,10,8,8,9,10,1,148159355,11184116,695556888,100000000000,663271429104000,(6722532445729/777967210017587200),⟨0,0,0,0,44642857,2946428571,0,290178571⟩⟩
theorem slice2_6can_valid:Valid slice2_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_6can_cover:Covers 8 8 9 10 1 (23145371/2182400) (1145253419/107374080):=
  cover_leaf slice2_6can slice2_6can_valid (by unfold Priced;decide +kernel)
def slice2_7can:Plan:=⟨(1145253419/107374080),(1439693231/134217600),2,10,8,8,9,10,1,148032379,11247604,693578061,100000000000,663271429104000,(6719026320929/775753929483878400),⟨0,0,0,0,44642857,2946428571,0,290178571⟩⟩
theorem slice2_7can_valid:Valid slice2_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_7can_cover:Covers 8 8 9 10 1 (1145253419/107374080) (1439693231/134217600):=
  cover_leaf slice2_7can slice2_7can_valid (by unfold Priced;decide +kernel)
def slice2_8can:Plan:=⟨(1439693231/134217600),(1930426251/178956800),2,11,8,8,9,10,1,153815243,11311092,672531530,10000000000,71456111584000,(441528804429/45132826982481920),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_8can_valid:Valid slice2_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_8can_cover:Covers 8 8 9 10 1 (1439693231/134217600) (1930426251/178956800):=
  cover_leaf slice2_8can slice2_8can_valid (by unfold Priced;decide +kernel)
def slice2_9can:Plan:=⟨(1930426251/178956800),(264717481/24403200),2,11,8,8,9,10,1,153688267,11374580,672531530,10000000000,71456111584000,(11032575138693/1128320674562048000),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_9can_valid:Valid slice2_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_9can_cover:Covers 8 8 9 10 1 (1930426251/178956800) (264717481/24403200):=
  cover_leaf slice2_9can slice2_9can_valid (by unfold Priced;decide +kernel)
def slice2_10can:Plan:=⟨(264717481/24403200),(5856290411/536870400),2,11,8,8,9,10,1,153561291,11438068,670681372,10000000000,71456111584000,(11026930166661/1125216624522035200),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_10can_valid:Valid slice2_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_10can_cover:Covers 8 8 9 10 1 (264717481/24403200) (5856290411/536870400):=
  cover_leaf slice2_10can slice2_10can_valid (by unfold Priced;decide +kernel)
def slice2_11can:Plan:=⟨(5856290411/536870400),(24536651/2236960),2,11,8,8,9,10,1,153434315,11501556,670681372,10000000000,71456111584000,(11021285194629/1125216624522035200),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem slice2_11can_valid:Valid slice2_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_11can_cover:Covers 8 8 9 10 1 (5856290411/536870400) (24536651/2236960):=
  cover_leaf slice2_11can slice2_11can_valid (by unfold Priced;decide +kernel)
def slice2_12can:Plan:=⟨(24536651/2236960),(5921302069/536870400),2,11,8,8,9,10,1,153307339,11565044,670681372,10000000000,71456111584000,(11015640222597/1125216624522035200),⟨0,0,0,0,0,251972854,0,25197285⟩⟩
theorem slice2_12can_valid:Valid slice2_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_12can_cover:Covers 8 8 9 10 1 (24536651/2236960) (5921302069/536870400):=
  cover_leaf slice2_12can slice2_12can_valid (by unfold Priced;decide +kernel)
def slice2_13can:Plan:=⟨(5921302069/536870400),(2976903949/268435200),2,11,8,8,9,10,1,153180363,11628532,670681372,10000000000,71456111584000,(2201999050113/225043324904407040),⟨0,0,0,0,0,251972854,0,25197285⟩⟩
theorem slice2_13can_valid:Valid slice2_13can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_13can_cover:Covers 8 8 9 10 1 (5921302069/536870400) (2976903949/268435200):=
  cover_leaf slice2_13can slice2_13can_valid (by unfold Priced;decide +kernel)
def slice2_14can:Plan:=⟨(2976903949/268435200),(1504704889/134217600),2,13,8,8,9,10,1,164746093,11755507,630770144,100000000000,820733333376000,(2625482799269/211651339044782080),⟨0,0,0,0,0,1927083333,0,192708333⟩⟩
theorem slice2_14can_valid:Valid slice2_14can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_14can_cover:Covers 8 8 9 10 1 (2976903949/268435200) (1504704889/134217600):=
  cover_leaf slice2_14can slice2_14can_valid (by unfold Priced;decide +kernel)
def slice2_15can:Plan:=⟨(1504704889/134217600),(1013971869/89478400),2,12,8,8,9,10,1,158582301,11882483,647523688,100000000000,767482609241600,(12007574896589/1086364477869260800),⟨0,0,0,0,0,2133152174,0,213315217⟩⟩
theorem slice2_15can_valid:Valid slice2_15can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_15can_cover:Covers 8 8 9 10 1 (1504704889/134217600) (1013971869/89478400):=
  cover_leaf slice2_15can slice2_15can_valid (by unfold Priced;decide +kernel)
def slice2_16can:Plan:=⟨(1013971869/89478400),(74448821/4194300),0,5,8,8,9,10,1,118196799,18612206,695556888,10000000000,41006666662400,(34699982909/9116803242393600),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem slice2_16can_valid:Valid slice2_16can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice2_16can_cover:Covers 8 8 9 10 1 (1013971869/89478400) (74448821/4194300):=
  cover_leaf slice2_16can slice2_16can_valid (by unfold Priced;decide +kernel)
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):=(join (join (join (join slice2_0can_cover slice2_1can_cover) (join slice2_2can_cover slice2_3can_cover)) (join (join slice2_4can_cover slice2_5can_cover) (join slice2_6can_cover slice2_7can_cover))) (join (join (join slice2_8can_cover slice2_9can_cover) (join slice2_10can_cover slice2_11can_cover)) (join (join slice2_12can_cover slice2_13can_cover) (join slice2_14can_cover (join slice2_15can_cover slice2_16can_cover)))))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
