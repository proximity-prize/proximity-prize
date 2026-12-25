/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G05P05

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
def slice6_0can:Plan:=⟨(9437173/1048575),(25515321/2796200),2,5,6,4,8,9,0,121841895,9568246,845035487,10000000000,45762307764800,(3083990949747/708867144653209600),⟨692307692,0,173076923,0,830113636,1883493230,0,19230769⟩⟩
theorem slice6_0can_valid:Valid slice6_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_0can_cover:Covers 6 4 8 9 0 (9437173/1048575) (25515321/2796200):=
  cover_leaf slice6_0can slice6_0can_valid (by unfold Priced;decide +kernel)
def slice6_1can:Plan:=⟨(25515321/2796200),(30828101/3355440),2,7,6,4,8,9,0,133530503,9633782,782641155,10000000000,53865384609600,(95526012557/16413174634905600),⟨865384615,0,216346154,0,701596154,701596154,0,24038462⟩⟩
theorem slice6_1can_valid:Valid slice6_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_1can_cover:Covers 6 4 8 9 0 (25515321/2796200) (30828101/3355440):=
  cover_leaf slice6_1can slice6_1can_valid (by unfold Priced;decide +kernel)
def slice6_2can:Plan:=⟨(30828101/3355440),(103109863/11184800),2,9,6,4,8,9,0,145284647,9666550,731012601,100000000000,626084615515200,(9333538771159/1226435630569881600),⟨10384615385,0,2596153846,0,4951510989,4951510989,0,288461538⟩⟩
theorem slice6_2can_valid:Valid slice6_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_2can_cover:Covers 6 4 8 9 0 (30828101/3355440) (103109863/11184800):=
  cover_leaf slice6_2can slice6_2can_valid (by unfold Priced;decide +kernel)
def slice6_3can:Plan:=⟨(103109863/11184800),(38797271/4194300),2,9,6,4,8,9,0,145219111,9699318,731012601,100000000000,626084615515200,(9330938630359/1226435630569881600),⟨10384615385,0,2596153846,0,4951510989,4951510989,0,288461538⟩⟩
theorem slice6_3can_valid:Valid slice6_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_3can_cover:Covers 6 4 8 9 0 (103109863/11184800) (38797271/4194300):=
  cover_leaf slice6_3can slice6_3can_valid (by unfold Priced;decide +kernel)
def slice6_4can:Plan:=⟨(38797271/4194300),(311426747/33554400),2,11,6,4,8,9,0,156973255,9732086,683850447,100000000000,719915384609600,(642969374189/65560609491517440),⟨12115384615,0,3028846154,0,3193090340,3193090340,0,336538462⟩⟩
theorem slice6_4can_valid:Valid slice6_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_4can_cover:Covers 6 4 8 9 0 (38797271/4194300) (311426747/33554400):=
  cover_leaf slice6_4can slice6_4can_valid (by unfold Priced;decide +kernel)
def slice6_5can:Plan:=⟨(311426747/33554400),(52079221/5592400),2,11,6,4,8,9,0,156907719,9764854,683850447,100000000000,719915384609600,(2499762137071/254957925800345600),⟨12115384615,0,3028846154,0,3193090340,3193090340,0,336538462⟩⟩
theorem slice6_5can_valid:Valid slice6_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_5can_cover:Covers 6 4 8 9 0 (311426747/33554400) (52079221/5592400):=
  cover_leaf slice6_5can slice6_5can_valid (by unfold Priced;decide +kernel)
def slice6_6can:Plan:=⟨(52079221/5592400),(62704781/6710880),2,10,6,4,8,9,0,150932341,9797623,705622845,10000000000,67220000000000,(341456751181/39461289616998400),⟨1125000000,0,281250000,0,404647436,404647436,0,31250000⟩⟩
theorem slice6_6can_valid:Valid slice6_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_6can_cover:Covers 6 4 8 9 0 (52079221/5592400) (62704781/6710880):=
  cover_leaf slice6_6can slice6_6can_valid (by unfold Priced;decide +kernel)
def slice6_7can:Plan:=⟨(62704781/6710880),(78643121/8388600),2,10,6,4,8,9,0,150866805,9830391,705622845,100000000000,672200000000000,(5120454892163/591919344254976000),⟨11250000000,0,2812500000,0,4046474359,4046474359,0,312500000⟩⟩
theorem slice6_7can_valid:Valid slice6_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_7can_cover:Covers 6 4 8 9 0 (62704781/6710880) (78643121/8388600):=
  cover_leaf slice6_7can slice6_7can_valid (by unfold Priced;decide +kernel)
def slice6_8can:Plan:=⟨(78643121/8388600),(105207021/11184800),2,11,6,4,8,9,0,156711109,9863159,681937577,10000000000,71991538512000,(1404978278719/143012675348070400),⟨1211538462,0,302884615,0,319309034,319309034,0,33653846⟩⟩
theorem slice6_8can_valid:Valid slice6_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_8can_cover:Covers 6 4 8 9 0 (78643121/8388600) (105207021/11184800):=
  cover_leaf slice6_8can slice6_8can_valid (by unfold Priced;decide +kernel)
def slice6_9can:Plan:=⟨(105207021/11184800),(158334821/16777200),2,11,6,4,8,9,0,156645573,9895927,681937577,100000000000,719915384609600,(1404598974783/143012675348070400),⟨12115384615,0,3028846154,0,3193090340,3193090340,0,336538462⟩⟩
theorem slice6_9can_valid:Valid slice6_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_9can_cover:Covers 6 4 8 9 0 (105207021/11184800) (158334821/16777200):=
  cover_leaf slice6_9can slice6_9can_valid (by unfold Priced;decide +kernel)
def slice6_10can:Plan:=⟨(158334821/16777200),(317718221/33554400),2,12,6,4,8,9,0,162489877,9928695,661581207,100000000000,771630769228800,(1753203113131/158564154448281600),⟨16567725753,847826087,3506061873,0,2658235786,2658235786,0,295359532⟩⟩
theorem slice6_10can_valid:Valid slice6_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_10can_cover:Covers 6 4 8 9 0 (158334821/16777200) (317718221/33554400):=
  cover_leaf slice6_10can slice6_10can_valid (by unfold Priced;decide +kernel)
def slice6_11can:Plan:=⟨(317718221/33554400),(3183767281/335544000),2,11,6,4,8,9,0,156538881,9949273,681937577,10000000000,71991538512000,(11231851771953/1144101402784563200),⟨1211538462,0,302884615,0,319309034,319309034,0,33653846⟩⟩
theorem slice6_11can_valid:Valid slice6_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_11can_cover:Covers 6 4 8 9 0 (317718221/33554400) (3183767281/335544000):=
  cover_leaf slice6_11can slice6_11can_valid (by unfold Priced;decide +kernel)
def slice6_12can:Plan:=⟨(3183767281/335544000),(2377/250),2,11,6,4,8,9,0,156497723,9969852,681937577,10000000000,71991538512000,(22459892169053/2288202805569126400),⟨1211538462,0,302884615,0,319309034,319309034,0,33653846⟩⟩
theorem slice6_12can_valid:Valid slice6_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice6_12can_cover:Covers 6 4 8 9 0 (3183767281/335544000) (2377/250):=
  cover_leaf slice6_12can slice6_12can_valid (by unfold Priced;decide +kernel)
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (2377/250):=(join (join (join slice6_0can_cover (join slice6_1can_cover slice6_2can_cover)) (join slice6_3can_cover (join slice6_4can_cover slice6_5can_cover))) (join (join slice6_6can_cover (join slice6_7can_cover slice6_8can_cover)) (join (join slice6_9can_cover slice6_10can_cover) (join slice6_11can_cover slice6_12can_cover))))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
