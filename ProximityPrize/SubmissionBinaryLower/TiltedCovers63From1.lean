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
def plan1_0:Plan:=⟨(11534323/1048575),(31107721/2796200),2,5,8,4,10,11,0,117685195,11665396,823000950,10000000000,46480333358400,(86989744149/9588656046080000),⟨426250000,0,71041667,0,2427291667,2427291667,0,6458333⟩⟩
theorem plan1_0_valid:Valid plan1_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_0_cover:Covers 8 4 10 11 0 (11534323/1048575) (31107721/2796200):=
  cover_leaf plan1_0 plan1_0_valid (by unfold Priced;decide +kernel)
def plan1_1a:Plan:=⟨(31107721/2796200),(37538981/3355440),2,9,8,4,10,11,0,141199883,11730932,714552553,10000000000,63693666664000,(1816966711927/119882025250324480),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_1a_valid:Valid plan1_1a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_1a_cover:Covers 8 4 10 11 0 (31107721/2796200) (37538981/3355440):=
  cover_leaf plan1_1a plan1_1a_valid (by unfold Priced;decide +kernel)
def plan1_1b:Plan:=⟨(37538981/3355440),(47185871/4194300),2,8,8,4,10,11,0,135157371,11796468,738335001,100000000000,591503333814400,(25971772381/1935500905021440),⟨8387499999,0,1397916667,0,5506944445,6904861112,0,127083334⟩⟩
theorem plan1_1b_valid:Valid plan1_1b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_1b_cover:Covers 8 4 10 11 0 (37538981/3355440) (47185871/4194300):=
  cover_leaf plan1_1b plan1_1b_valid (by unfold Priced;decide +kernel)
def plan1_2L:Plan:=⟨(47185871/4194300),(378535547/33554400),2,9,8,4,10,11,0,141003275,11829236,712466263,10000000000,63693666664000,(9081158366291/597660019353190400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_2L_valid:Valid plan1_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_2L_cover:Covers 8 4 10 11 0 (47185871/4194300) (378535547/33554400):=
  cover_leaf plan1_2L plan1_2L_valid (by unfold Priced;decide +kernel)
def plan1_2R:Plan:=⟨(378535547/33554400),(63264021/5592400),2,9,8,4,10,11,0,140937739,11862004,712466263,10000000000,63693666664000,(9079933301843/597660019353190400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_2R_valid:Valid plan1_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_2R_cover:Covers 8 4 10 11 0 (378535547/33554400) (63264021/5592400):=
  cover_leaf plan1_2R plan1_2R_valid (by unfold Priced;decide +kernel)
theorem plan1_2_cover:Covers 8 4 10 11 0 (47185871/4194300) (63264021/5592400):=
  join plan1_2L_cover plan1_2R_cover
def plan1_3L:Plan:=⟨(63264021/5592400),(76126541/6710880),2,9,8,4,10,11,0,140872201,11894773,712466263,10000000000,63693666664000,(9078708200009/597660019353190400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_3L_valid:Valid plan1_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_3L_cover:Covers 8 4 10 11 0 (63264021/5592400) (76126541/6710880):=
  cover_leaf plan1_3L plan1_3L_valid (by unfold Priced;decide +kernel)
def plan1_3R:Plan:=⟨(76126541/6710880),(95420321/8388600),2,9,8,4,10,11,0,140806665,11927541,712466263,10000000000,63693666664000,(9077483135561/597660019353190400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_3R_valid:Valid plan1_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_3R_cover:Covers 8 4 10 11 0 (76126541/6710880) (95420321/8388600):=
  cover_leaf plan1_3R plan1_3R_valid (by unfold Priced;decide +kernel)
theorem plan1_3_cover:Covers 8 4 10 11 0 (63264021/5592400) (95420321/8388600):=
  join plan1_3L_cover plan1_3R_cover
def plan1_4L_part1:Plan:=⟨(95420321/8388600),(764411147/67108800),2,9,8,4,10,11,0,140773897,11943925,712466263,10000000000,63693666664000,(9076870603337/597660019353190400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_4L_part1_valid:Valid plan1_4L_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_4L_part1_cover:Covers 8 4 10 11 0 (95420321/8388600) (764411147/67108800):=
  cover_leaf plan1_4L_part1 plan1_4L_part1_valid (by unfold Priced;decide +kernel)
def plan1_4L_part2:Plan:=⟨(764411147/67108800),(127576621/11184800),2,9,8,4,10,11,0,140741129,11960309,712466263,10000000000,63693666664000,(9076258071113/597660019353190400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_4L_part2_valid:Valid plan1_4L_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_4L_part2_cover:Covers 8 4 10 11 0 (764411147/67108800) (127576621/11184800):=
  cover_leaf plan1_4L_part2 plan1_4L_part2_valid (by unfold Priced;decide +kernel)
theorem plan1_4L_cover:Covers 8 4 10 11 0 (95420321/8388600) (127576621/11184800):=
  (join plan1_4L_part1_cover plan1_4L_part2_cover)
def plan1_4RL:Plan:=⟨(127576621/11184800),(153301661/13421760),2,9,8,4,10,11,0,140708361,11976693,712466263,10000000000,63693666664000,(9075645538889/597660019353190400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_4RL_valid:Valid plan1_4RL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_4RL_cover:Covers 8 4 10 11 0 (127576621/11184800) (153301661/13421760):=
  cover_leaf plan1_4RL plan1_4RL_valid (by unfold Priced;decide +kernel)
def plan1_4RR:Plan:=⟨(153301661/13421760),(191889221/16777200),2,13,8,4,10,11,0,164321353,11993077,629728027,100000000000,835620556036800,(39301791939/1650794239098880),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_4RR_valid:Valid plan1_4RR:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_4RR_cover:Covers 8 4 10 11 0 (153301661/13421760) (191889221/16777200):=
  cover_leaf plan1_4RR plan1_4RR_valid (by unfold Priced;decide +kernel)
theorem plan1_4R_cover:Covers 8 4 10 11 0 (127576621/11184800) (191889221/16777200):=
  join plan1_4RL_cover plan1_4RR_cover
theorem plan1_4_cover:Covers 8 4 10 11 0 (95420321/8388600) (191889221/16777200):=
  join plan1_4L_cover plan1_4R_cover
def plan1_5aL:Plan:=⟨(191889221/16777200),(256201821/22369600),2,13,8,4,10,11,0,164288585,12009461,629728027,100000000000,835620556036800,(196495950543/8253971195494400),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5aL_valid:Valid plan1_5aL:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5aL_cover:Covers 8 4 10 11 0 (191889221/16777200) (256201821/22369600):=
  cover_leaf plan1_5aL plan1_5aL_valid (by unfold Priced;decide +kernel)
def plan1_5aR_part1:Plan:=⟨(256201821/22369600),(307651901/26843520),2,9,8,4,10,11,0,140626441,12017653,712466263,10000000000,63693666664000,(9074114208329/597660019353190400),⟨976250000,0,162708333,0,580450269,580450269,0,14791667⟩⟩
theorem plan1_5aR_part1_valid:Valid plan1_5aR_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5aR_part1_cover:Covers 8 4 10 11 0 (256201821/22369600) (307651901/26843520):=
  cover_leaf plan1_5aR_part1 plan1_5aR_part1_valid (by unfold Priced;decide +kernel)
def plan1_5aR_part2:Plan:=⟨(307651901/26843520),(384827021/33554400),2,13,8,4,10,11,0,164255817,12025845,628107101,100000000000,835620556036800,(196482941391/8232725394227200),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5aR_part2_valid:Valid plan1_5aR_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5aR_part2_cover:Covers 8 4 10 11 0 (307651901/26843520) (384827021/33554400):=
  cover_leaf plan1_5aR_part2 plan1_5aR_part2_valid (by unfold Priced;decide +kernel)
theorem plan1_5aR_cover:Covers 8 4 10 11 0 (256201821/22369600) (384827021/33554400):=
  (join plan1_5aR_part1_cover plan1_5aR_part2_cover)
theorem plan1_5a_cover:Covers 8 4 10 11 0 (191889221/16777200) (384827021/33554400):=
  join plan1_5aL_cover plan1_5aR_cover
def plan1_5bL_L:Plan:=⟨(384827021/33554400),(513452221/44739200),2,13,8,4,10,11,0,164239433,12034037,628107101,100000000000,835620556036800,(39295287363/1646545078845440),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5bL_L_valid:Valid plan1_5bL_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bL_L_cover:Covers 8 4 10 11 0 (384827021/33554400) (513452221/44739200):=
  cover_leaf plan1_5bL_L plan1_5bL_L_valid (by unfold Priced;decide +kernel)
def plan1_5bL_R:Plan:=⟨(513452221/44739200),(770702621/67108800),2,13,8,4,10,11,0,164223049,12042229,628107101,100000000000,835620556036800,(196469932239/8232725394227200),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5bL_R_valid:Valid plan1_5bL_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bL_R_cover:Covers 8 4 10 11 0 (513452221/44739200) (770702621/67108800):=
  cover_leaf plan1_5bL_R plan1_5bL_R_valid (by unfold Priced;decide +kernel)
theorem plan1_5bL_cover:Covers 8 4 10 11 0 (384827021/33554400) (770702621/67108800):=
  join plan1_5bL_L_cover plan1_5bL_R_cover
def plan1_5bRL_part1:Plan:=⟨(770702621/67108800),(1027953021/89478400),2,13,8,4,10,11,0,164214857,12046325,628107101,100000000000,835620556036800,(196466679951/8232725394227200),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5bRL_part1_valid:Valid plan1_5bRL_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRL_part1_cover:Covers 8 4 10 11 0 (770702621/67108800) (1027953021/89478400):=
  cover_leaf plan1_5bRL_part1 plan1_5bRL_part1_valid (by unfold Priced;decide +kernel)
def plan1_5bRL_part2:Plan:=⟨(1027953021/89478400),(1542453821/134217600),2,13,8,4,10,11,0,164206665,12050421,628107101,100000000000,835620556036800,(196463427663/8232725394227200),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5bRL_part2_valid:Valid plan1_5bRL_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRL_part2_cover:Covers 8 4 10 11 0 (1027953021/89478400) (1542453821/134217600):=
  cover_leaf plan1_5bRL_part2 plan1_5bRL_part2_valid (by unfold Priced;decide +kernel)
theorem plan1_5bRL_cover:Covers 8 4 10 11 0 (770702621/67108800) (1542453821/134217600):=
  (join plan1_5bRL_part1_cover plan1_5bRL_part2_cover)
def plan1_5bRR_part1:Plan:=⟨(1542453821/134217600),(10286562673/894784000),2,13,8,4,10,11,0,164198375,12054566,628107101,100000000000,835620556036800,(12573448733967/526894425230540800),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part1_valid:Valid plan1_5bRR_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part1_cover:Covers 8 4 10 11 0 (1542453821/134217600) (10286562673/894784000):=
  cover_leaf plan1_5bRR_part1 plan1_5bRR_part1_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part2:Plan:=⟨(10286562673/894784000),(61729987637/5368704000),2,13,8,4,10,11,0,164194229,12056639,628107101,100000000000,835620556036800,(6286671695163/263447212615270400),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part2_valid:Valid plan1_5bRR_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part2_cover:Covers 8 4 10 11 0 (10286562673/894784000) (61729987637/5368704000):=
  cover_leaf plan1_5bRR_part2 plan1_5bRR_part2_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part3:Plan:=⟨(61729987637/5368704000),(15435149809/1342176000),2,13,8,4,10,11,0,164190085,12058711,628107101,100000000000,835620556036800,(6286619048751/263447212615270400),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part3_valid:Valid plan1_5bRR_part3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part3_cover:Covers 8 4 10 11 0 (61729987637/5368704000) (15435149809/1342176000):=
  cover_leaf plan1_5bRR_part3 plan1_5bRR_part3_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part4:Plan:=⟨(15435149809/1342176000),(4116747389/357913600),2,13,8,4,10,11,0,164185939,12060784,628107101,100000000000,835620556036800,(12573132753861/526894425230540800),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part4_valid:Valid plan1_5bRR_part4:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part4_cover:Covers 8 4 10 11 0 (15435149809/1342176000) (4116747389/357913600):=
  cover_leaf plan1_5bRR_part4 plan1_5bRR_part4_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part5:Plan:=⟨(4116747389/357913600),(30880911217/2684352000),2,13,8,4,10,11,0,164181795,12062856,628107101,100000000000,835620556036800,(12573027461037/526894425230540800),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part5_valid:Valid plan1_5bRR_part5:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part5_cover:Covers 8 4 10 11 0 (4116747389/357913600) (30880911217/2684352000):=
  cover_leaf plan1_5bRR_part5 plan1_5bRR_part5_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part6:Plan:=⟨(30880911217/2684352000),(61772434033/5368704000),2,13,8,4,10,11,0,164177649,12064929,628107101,100000000000,835620556036800,(3143230529349/131723606307635200),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part6_valid:Valid plan1_5bRR_part6:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part6_cover:Covers 8 4 10 11 0 (30880911217/2684352000) (61772434033/5368704000):=
  cover_leaf plan1_5bRR_part6 plan1_5bRR_part6_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part7:Plan:=⟨(61772434033/5368704000),(24711095933/2147481600),2,13,8,4,10,11,0,164175577,12065965,628107101,100000000000,835620556036800,(1571608683873/65861803153817600),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part7_valid:Valid plan1_5bRR_part7:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part7_cover:Covers 8 4 10 11 0 (61772434033/5368704000) (24711095933/2147481600):=
  cover_leaf plan1_5bRR_part7 plan1_5bRR_part7_valid (by unfold Priced;decide +kernel)
def plan1_5bRR_part8:Plan:=⟨(24711095933/2147481600),(11508/1000),2,13,8,4,10,11,0,164173503,12067002,628107101,100000000000,835620556036800,(2514563354751/105378885046108160),⟨16676041666,307291667,2625694445,0,0,2318402778,0,210763889⟩⟩
theorem plan1_5bRR_part8_valid:Valid plan1_5bRR_part8:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan1_5bRR_part8_cover:Covers 8 4 10 11 0 (24711095933/2147481600) (11508/1000):=
  cover_leaf plan1_5bRR_part8 plan1_5bRR_part8_valid (by unfold Priced;decide +kernel)
theorem plan1_5bRR_cover:Covers 8 4 10 11 0 (1542453821/134217600) (11508/1000):=
  (join (join (join (join (join (join (join plan1_5bRR_part1_cover plan1_5bRR_part2_cover) plan1_5bRR_part3_cover) plan1_5bRR_part4_cover) plan1_5bRR_part5_cover) plan1_5bRR_part6_cover) plan1_5bRR_part7_cover) plan1_5bRR_part8_cover)
theorem plan1_5bR_cover:Covers 8 4 10 11 0 (770702621/67108800) (11508/1000):=
  join plan1_5bRL_cover plan1_5bRR_cover
theorem plan1_5b_cover:Covers 8 4 10 11 0 (384827021/33554400) (11508/1000):=
  join plan1_5bL_cover plan1_5bR_cover
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (11508/1000):=(join (join plan1_0_cover (join (join plan1_1a_cover plan1_1b_cover) plan1_2_cover)) (join plan1_3_cover (join plan1_4_cover (join plan1_5a_cover plan1_5b_cover))))
end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
