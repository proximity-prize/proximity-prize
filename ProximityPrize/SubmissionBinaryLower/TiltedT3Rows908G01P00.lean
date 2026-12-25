/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G00P00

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
def slice1_0can:Plan:=⟨(11534323/1048575),(185597747/16777200),2,5,8,4,10,11,0,117778667,11599860,822235183,100000000000,464803333364800,(53604751459/12316801132134400),⟨4262500000,0,710416667,0,23562500000,24272916667,0,64583333⟩⟩
theorem slice1_0can_valid:Valid slice1_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_0can_cover:Covers 8 4 10 11 0 (11534323/1048575) (185597747/16777200):=
  cover_leaf slice1_0can slice1_0can_valid (by unfold Priced;decide +kernel)
def slice1_1can:Plan:=⟨(185597747/16777200),(31107721/2796200),2,7,8,4,10,11,0,129467275,11665396,765440233,100000000000,547670000000000,(14887328486253/2568391224826265600),⟨7012500000,0,1168750000,0,7035714286,8204464286,0,106250000⟩⟩
theorem slice1_1can_valid:Valid slice1_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_1can_cover:Covers 8 4 10 11 0 (185597747/16777200) (31107721/2796200):=
  cover_leaf slice1_1can slice1_1can_valid (by unfold Priced;decide +kernel)
def slice1_2can:Plan:=⟨(31107721/2796200),(37538981/3355440),2,7,8,4,10,11,0,129336203,11730932,763044487,10000000000,54767000000000,(14879090217837/2560352435201638400),⟨701250000,0,116875000,0,820446429,820446429,0,10625000⟩⟩
theorem slice1_2can_valid:Valid slice1_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_2can_cover:Covers 8 4 10 11 0 (31107721/2796200) (37538981/3355440):=
  cover_leaf slice1_2can slice1_2can_valid (by unfold Priced;decide +kernel)
def slice1_3can:Plan:=⟨(37538981/3355440),(125479463/11184800),2,8,8,4,10,11,0,135180507,11763700,737648124,100000000000,591503333419200,(21428993507/3222833830297600),⟨8387500000,0,1397916667,0,6904861111,6904861111,0,127083333⟩⟩
theorem slice1_3can_valid:Valid slice1_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_3can_cover:Covers 8 4 10 11 0 (37538981/3355440) (125479463/11184800):=
  cover_leaf slice1_3can slice1_3can_valid (by unfold Priced;decide +kernel)
def slice1_4can:Plan:=⟨(125479463/11184800),(47185871/4194300),2,8,8,4,10,11,0,135114971,11796468,737648124,100000000000,591503333419200,(21423177187/3222833830297600),⟨8387500000,0,1397916667,0,6904861111,6904861111,0,127083333⟩⟩
theorem slice1_4can_valid:Valid slice1_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_4can_cover:Covers 8 4 10 11 0 (125479463/11184800) (47185871/4194300):=
  cover_leaf slice1_4can slice1_4can_valid (by unfold Priced;decide +kernel)
def slice1_5can:Plan:=⟨(47185871/4194300),(50401501/4473920),2,9,8,4,10,11,0,140992043,11812852,711803490,10000000000,63693666664000,(4544504019187/597104045064192000),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem slice1_5can_valid:Valid slice1_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_5can_cover:Covers 8 4 10 11 0 (47185871/4194300) (50401501/4473920):=
  cover_leaf slice1_5can slice1_5can_valid (by unfold Priced;decide +kernel)
def slice1_6can:Plan:=⟨(50401501/4473920),(378535547/33554400),2,9,8,4,10,11,0,140959275,11829236,711803490,10000000000,63693666664000,(4543891486963/597104045064192000),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem slice1_6can_valid:Valid slice1_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_6can_cover:Covers 8 4 10 11 0 (50401501/4473920) (378535547/33554400):=
  cover_leaf slice1_6can slice1_6can_valid (by unfold Priced;decide +kernel)
def slice1_7can:Plan:=⟨(378535547/33554400),(758119673/67108800),2,9,8,4,10,11,0,140926507,11845620,711803490,100000000000,636936666664000,(4543278954739/597104045064192000),⟨9762500000,0,1627083333,0,5804502688,5804502688,0,147916667⟩⟩
theorem slice1_7can_valid:Valid slice1_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_7can_cover:Covers 8 4 10 11 0 (378535547/33554400) (758119673/67108800):=
  cover_leaf slice1_7can slice1_7can_valid (by unfold Priced;decide +kernel)
def slice1_8can:Plan:=⟨(758119673/67108800),(63264021/5592400),2,9,8,4,10,11,0,140893739,11862004,711803490,100000000000,636936666664000,(908533284503/119420809012838400),⟨9762500000,0,1627083333,0,5804502688,5804502688,0,147916667⟩⟩
theorem slice1_8can_valid:Valid slice1_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_8can_cover:Covers 8 4 10 11 0 (758119673/67108800) (63264021/5592400):=
  cover_leaf slice1_8can slice1_8can_valid (by unfold Priced;decide +kernel)
def slice1_9can:Plan:=⟨(63264021/5592400),(69110621/6100800),2,11,8,4,10,11,0,152680651,11878388,668841367,100000000000,732603333438400,(2193065054061/224425921677885440),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem slice1_9can_valid:Valid slice1_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_9can_cover:Covers 8 4 10 11 0 (63264021/5592400) (69110621/6100800):=
  cover_leaf slice1_9can slice1_9can_valid (by unfold Priced;decide +kernel)
def slice1_10can:Plan:=⟨(69110621/6100800),(76126541/6710880),2,11,8,4,10,11,0,152647881,11894773,668841367,100000000000,732603333438400,(4385555633637/448851843355770880),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem slice1_10can_valid:Valid slice1_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_10can_cover:Covers 8 4 10 11 0 (69110621/6100800) (76126541/6710880):=
  cover_leaf slice1_10can slice1_10can_valid (by unfold Priced;decide +kernel)
def slice1_11can:Plan:=⟨(76126541/6710880),(254104663/22369600),2,11,8,4,10,11,0,152615113,11911157,668841367,100000000000,732603333438400,(4384981194213/448851843355770880),⟨12512500000,0,2085416667,0,3902724359,3902724359,0,189583333⟩⟩
theorem slice1_11can_valid:Valid slice1_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_11can_cover:Covers 8 4 10 11 0 (76126541/6710880) (254104663/22369600):=
  cover_leaf slice1_11can slice1_11can_valid (by unfold Priced;decide +kernel)
def slice1_12can:Plan:=⟨(254104663/22369600),(1525676557/134217600),2,11,8,4,10,11,0,152598729,11919349,668841367,10000000000,73260333433600,(4384693974501/448851843355770880),⟨1251250000,0,208541667,0,390272436,390272436,0,18958333⟩⟩
theorem slice1_12can_valid:Valid slice1_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_12can_cover:Covers 8 4 10 11 0 (254104663/22369600) (1525676557/134217600):=
  cover_leaf slice1_12can slice1_12can_valid (by unfold Priced;decide +kernel)
def slice1_13can:Plan:=⟨(1525676557/134217600),(95420321/8388600),2,11,8,4,10,11,0,152582345,11927541,667011429,10000000000,73260333433600,(1461468918263/149207930917355520),⟨1251250000,0,208541667,0,390272436,390272436,0,18958333⟩⟩
theorem slice1_13can_valid:Valid slice1_13can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_13can_cover:Covers 8 4 10 11 0 (1525676557/134217600) (95420321/8388600):=
  cover_leaf slice1_13can slice1_13can_valid (by unfold Priced;decide +kernel)
def slice1_14can:Plan:=⟨(95420321/8388600),(101851581/8947840),2,11,8,4,10,11,0,152565961,11935733,667011429,10000000000,73260333433600,(1461373178359/149207930917355520),⟨1251250000,0,208541667,0,390272436,390272436,0,18958333⟩⟩
theorem slice1_14can_valid:Valid slice1_14can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_14can_cover:Covers 8 4 10 11 0 (95420321/8388600) (101851581/8947840):=
  cover_leaf slice1_14can slice1_14can_valid (by unfold Priced;decide +kernel)
def slice1_15can:Plan:=⟨(101851581/8947840),(764411147/67108800),2,11,8,4,10,11,0,152549577,11943925,667011429,10000000000,73260333433600,(97418495897/9947195394490368),⟨1251250000,0,208541667,0,390272436,390272436,0,18958333⟩⟩
theorem slice1_15can_valid:Valid slice1_15can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_15can_cover:Covers 8 4 10 11 0 (101851581/8947840) (764411147/67108800):=
  cover_leaf slice1_15can slice1_15can_valid (by unfold Priced;decide +kernel)
def slice1_16can:Plan:=⟨(764411147/67108800),(1529870873/134217600),2,11,8,4,10,11,0,152533193,11952117,667011429,10000000000,73260333433600,(1461181698551/149207930917355520),⟨1251250000,0,208541667,0,390272436,390272436,0,18958333⟩⟩
theorem slice1_16can_valid:Valid slice1_16can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_16can_cover:Covers 8 4 10 11 0 (764411147/67108800) (1529870873/134217600):=
  cover_leaf slice1_16can slice1_16can_valid (by unfold Priced;decide +kernel)
def slice1_17can:Plan:=⟨(1529870873/134217600),(127576621/11184800),2,11,8,4,10,11,0,152516809,11960309,667011429,10000000000,73260333433600,(208726565521/21315418702479360),⟨1251250000,0,208541667,0,390272436,390272436,0,18958333⟩⟩
theorem slice1_17can_valid:Valid slice1_17can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_17can_cover:Covers 8 4 10 11 0 (1529870873/134217600) (127576621/11184800):=
  cover_leaf slice1_17can slice1_17can_valid (by unfold Priced;decide +kernel)
def slice1_18can:Plan:=⟨(127576621/11184800),(139269821/12201600),2,12,8,4,10,11,0,158410265,11968501,647523688,10000000000,78283666664000,(11999392004249/1086364477869260800),⟨1388750000,0,231458333,0,304568798,304568798,0,21041667⟩⟩
theorem slice1_18can_valid:Valid slice1_18can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_18can_cover:Covers 8 4 10 11 0 (127576621/11184800) (139269821/12201600):=
  cover_leaf slice1_18can slice1_18can_valid (by unfold Priced;decide +kernel)
def slice1_19can:Plan:=⟨(139269821/12201600),(153301661/13421760),2,12,8,4,10,11,0,158393881,11976693,647523688,10000000000,78283666664000,(11998612699289/1086364477869260800),⟨1388750000,0,231458333,0,304568798,304568798,0,21041667⟩⟩
theorem slice1_19can_valid:Valid slice1_19can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_19can_cover:Covers 8 4 10 11 0 (139269821/12201600) (153301661/13421760):=
  cover_leaf slice1_19can slice1_19can_valid (by unfold Priced;decide +kernel)
def slice1_20can:Plan:=⟨(153301661/13421760),(511355063/44739200),2,13,8,4,10,11,0,164287337,11984885,629142348,10000000000,83562055556800,(136225801351/10995059444940800),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_20can_valid:Valid slice1_20can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_20can_cover:Covers 8 4 10 11 0 (153301661/13421760) (511355063/44739200):=
  cover_leaf slice1_20can slice1_20can_valid (by unfold Priced;decide +kernel)
def slice1_21can:Plan:=⟨(511355063/44739200),(191889221/16777200),2,13,8,4,10,11,0,164270953,11993077,629142348,10000000000,83562055556800,(136217128583/10995059444940800),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_21can_valid:Valid slice1_21can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_21can_cover:Covers 8 4 10 11 0 (511355063/44739200) (191889221/16777200):=
  cover_leaf slice1_21can slice1_21can_valid (by unfold Priced;decide +kernel)
def slice1_22can:Plan:=⟨(191889221/16777200),(1536162347/134217600),2,13,8,4,10,11,0,164254569,12001269,629142348,10000000000,83562055556800,(27241691163/2199011888988160),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_22can_valid:Valid slice1_22can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_22can_cover:Covers 8 4 10 11 0 (191889221/16777200) (1536162347/134217600):=
  cover_leaf slice1_22can slice1_22can_valid (by unfold Priced;decide +kernel)
def slice1_23can:Plan:=⟨(1536162347/134217600),(256201821/22369600),2,13,8,4,10,11,0,164238185,12009461,629142348,10000000000,83562055556800,(136199783047/10995059444940800),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_23can_valid:Valid slice1_23can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_23can_cover:Covers 8 4 10 11 0 (1536162347/134217600) (256201821/22369600):=
  cover_leaf slice1_23can slice1_23can_valid (by unfold Priced;decide +kernel)
def slice1_24can:Plan:=⟨(256201821/22369600),(307651901/26843520),2,12,8,4,10,11,0,158311961,12017653,647523688,10000000000,78283666664000,(5985199024919/543182238934630400),⟨1388750000,0,231458333,0,304568798,304568798,0,21041667⟩⟩
theorem slice1_24can_valid:Valid slice1_24can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_24can_cover:Covers 8 4 10 11 0 (256201821/22369600) (307651901/26843520):=
  cover_leaf slice1_24can slice1_24can_valid (by unfold Priced;decide +kernel)
def slice1_25can:Plan:=⟨(307651901/26843520),(384827021/33554400),2,13,8,4,10,11,0,164205417,12025845,629142348,100000000000,835620555556800,(136182437511/10995059444940800),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem slice1_25can_valid:Valid slice1_25can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_25can_cover:Covers 8 4 10 11 0 (307651901/26843520) (384827021/33554400):=
  cover_leaf slice1_25can slice1_25can_valid (by unfold Priced;decide +kernel)
def slice1_26can:Plan:=⟨(384827021/33554400),(513452221/44739200),2,13,8,4,10,11,0,164189033,12034037,629142348,100000000000,835620555556800,(136173764743/10995059444940800),⟨16676041667,307291667,2625694444,0,2318402778,2318402778,0,210763889⟩⟩
theorem slice1_26can_valid:Valid slice1_26can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_26can_cover:Covers 8 4 10 11 0 (384827021/33554400) (513452221/44739200):=
  cover_leaf slice1_26can slice1_26can_valid (by unfold Priced;decide +kernel)
def slice1_27can:Plan:=⟨(513452221/44739200),(1027953021/89478400),2,13,8,4,10,11,0,164164457,12046325,627522932,10000000000,83562055556800,(408482266773/32900274297241600),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_27can_valid:Valid slice1_27can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_27can_cover:Covers 8 4 10 11 0 (513452221/44739200) (1027953021/89478400):=
  cover_leaf slice1_27can slice1_27can_valid (by unfold Priced;decide +kernel)
def slice1_28can:Plan:=⟨(1027953021/89478400),(61729987637/5368704000),2,13,8,4,10,11,0,164143829,12056639,627522932,10000000000,83562055556800,(653519214183/52640438875586560),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_28can_valid:Valid slice1_28can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_28can_cover:Covers 8 4 10 11 0 (1027953021/89478400) (61729987637/5368704000):=
  cover_leaf slice1_28can slice1_28can_valid (by unfold Priced;decide +kernel)
def slice1_29can:Plan:=⟨(61729987637/5368704000),(2877/250),2,13,8,4,10,11,0,164123103,12067002,627522932,10000000000,83562055556800,(6534665525259/526404388755865600),⟨1667604167,30729167,262569444,0,231840278,231840278,0,21076389⟩⟩
theorem slice1_29can_valid:Valid slice1_29can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice1_29can_cover:Covers 8 4 10 11 0 (61729987637/5368704000) (2877/250):=
  cover_leaf slice1_29can slice1_29can_valid (by unfold Priced;decide +kernel)
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):=(join (join (join (join slice1_0can_cover (join slice1_1can_cover slice1_2can_cover)) (join (join slice1_3can_cover slice1_4can_cover) (join slice1_5can_cover slice1_6can_cover))) (join (join (join slice1_7can_cover slice1_8can_cover) (join slice1_9can_cover slice1_10can_cover)) (join (join slice1_11can_cover slice1_12can_cover) (join slice1_13can_cover slice1_14can_cover)))) (join (join (join slice1_15can_cover (join slice1_16can_cover slice1_17can_cover)) (join (join slice1_18can_cover slice1_19can_cover) (join slice1_20can_cover slice1_21can_cover))) (join (join (join slice1_22can_cover slice1_23can_cover) (join slice1_24can_cover slice1_25can_cover)) (join (join slice1_26can_cover slice1_27can_cover) (join slice1_28can_cover slice1_29can_cover)))))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
