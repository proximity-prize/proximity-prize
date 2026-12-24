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
def plan2_0:Plan:=⟨(10485748/1048575),(458227191/44739200),1,9,8,8,9,10,1,130705573,10739700,775897449,100000000000,514133333814400,(1090058738601/108478325797683200),⟨29604166666,2989583334,11666666667,0,11289862513,7352362513,0,473958334⟩⟩
theorem plan2_0_valid:Valid plan2_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_0_cover:Covers 8 8 9 10 1 (10485748/1048575) (458227191/44739200):=
  cover_leaf plan2_0 plan2_0_valid (by unfold Priced;decide +kernel)
def plan2_1:Plan:=⟨(458227191/44739200),(111274759/10737408),2,9,8,8,9,10,1,142928395,10866676,720885384,10000000000,62802222216000,(380713006553/25196770413772800),⟨1767361111,202430556,552777778,0,755034722,527951389,0,12326389⟩⟩
theorem plan2_1_valid:Valid plan2_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_1_cover:Covers 8 8 9 10 1 (458227191/44739200) (111274759/10737408):=
  cover_leaf plan2_1 plan2_1_valid (by unfold Priced;decide +kernel)
def plan2_2_part1:Plan:=⟨(111274759/10737408),(1865414593/178956800),2,11,8,8,9,10,1,154624299,10930164,675019805,10000000000,71456111584000,(43226744649579/2264990614552576000),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_2_part1_valid:Valid plan2_2_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_2_part1_cover:Covers 8 8 9 10 1 (111274759/10737408) (1865414593/178956800):=
  cover_leaf plan2_2_part1 plan2_2_part1_valid (by unfold Priced;decide +kernel)
def plan2_2_part2:Plan:=⟨(1865414593/178956800),(22696571/2164800),2,11,8,8,9,10,1,154497323,10993652,675019805,10000000000,71456111584000,(43215302715243/2264990614552576000),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_2_part2_valid:Valid plan2_2_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_2_part2_cover:Covers 8 8 9 10 1 (1865414593/178956800) (22696571/2164800):=
  cover_leaf plan2_2_part2 plan2_2_part2_valid (by unfold Priced;decide +kernel)
theorem plan2_2_cover:Covers 8 8 9 10 1 (111274759/10737408) (22696571/2164800):=
  (join plan2_2_part1_cover plan2_2_part2_cover)
def plan2_3_part1:Plan:=⟨(22696571/2164800),(5661255437/536870400),2,11,8,8,9,10,1,154370347,11057140,675019805,10000000000,71456111584000,(43203860780907/2264990614552576000),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_3_part1_valid:Valid plan2_3_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_3_part1_cover:Covers 8 8 9 10 1 (22696571/2164800) (5661255437/536870400):=
  cover_leaf plan2_3_part1 plan2_3_part1_valid (by unfold Priced;decide +kernel)
def plan2_3_part2:Plan:=⟨(5661255437/536870400),(23145371/2182400),2,11,8,8,9,10,1,154243371,11120628,673157676,10000000000,71456111584000,(14397472948857/752914115487334400),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_3_part2_valid:Valid plan2_3_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_3_part2_cover:Covers 8 8 9 10 1 (5661255437/536870400) (23145371/2182400):=
  cover_leaf plan2_3_part2 plan2_3_part2_valid (by unfold Priced;decide +kernel)
theorem plan2_3_cover:Covers 8 8 9 10 1 (22696571/2164800) (23145371/2182400):=
  (join plan2_3_part1_cover plan2_3_part2_cover)
def plan2_4990:Plan:=⟨(23145371/2182400),(1145253419/107374080),2,9,8,8,9,10,1,142293515,11184116,718762005,10000000000,61784286038400,(405117933469/26797389801062400),⟨0,0,0,0,129017857,396875000,0,26785714⟩⟩
theorem plan2_4990_valid:Valid plan2_4990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_4990_cover:Covers 8 8 9 10 1 (23145371/2182400) (1145253419/107374080):=
  cover_leaf plan2_4990 plan2_4990_valid (by unfold Priced;decide +kernel)
def plan2_4991:Plan:=⟨(1145253419/107374080),(1439693231/134217600),2,9,8,8,9,10,1,142166539,11247604,718762005,10000000000,61784286038400,(405010892701/26797389801062400),⟨0,0,0,0,129017857,396875000,0,26785714⟩⟩
theorem plan2_4991_valid:Valid plan2_4991:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_4991_cover:Covers 8 8 9 10 1 (1145253419/107374080) (1439693231/134217600):=
  cover_leaf plan2_4991 plan2_4991_valid (by unfold Priced;decide +kernel)
theorem plan2_4_cover:Covers 8 8 9 10 1 (23145371/2182400) (1439693231/134217600):=
 join plan2_4990_cover plan2_4991_cover
def plan2_5_part1:Plan:=⟨(1439693231/134217600),(1930426251/178956800),2,11,8,8,9,10,1,153862443,11311092,673157676,10000000000,71456111584000,(21556179952357/1129371173231001600),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_5_part1_valid:Valid plan2_5_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_5_part1_cover:Covers 8 8 9 10 1 (1439693231/134217600) (1930426251/178956800):=
  cover_leaf plan2_5_part1 plan2_5_part1_valid (by unfold Priced;decide +kernel)
def plan2_5_part2:Plan:=⟨(1930426251/178956800),(264717481/24403200),2,11,8,8,9,10,1,153735467,11374580,671305793,10000000000,71456111584000,(862021399213/45050569164849152),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_5_part2_valid:Valid plan2_5_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_5_part2_cover:Covers 8 8 9 10 1 (1930426251/178956800) (264717481/24403200):=
  cover_leaf plan2_5_part2 plan2_5_part2_valid (by unfold Priced;decide +kernel)
theorem plan2_5_cover:Covers 8 8 9 10 1 (1439693231/134217600) (264717481/24403200):=
  (join plan2_5_part1_cover plan2_5_part2_cover)
def plan2_6_part1:Plan:=⟨(264717481/24403200),(5856290411/536870400),2,11,8,8,9,10,1,153608491,11438068,671305793,10000000000,71456111584000,(21544890008293/1126264229121228800),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_6_part1_valid:Valid plan2_6_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_6_part1_cover:Covers 8 8 9 10 1 (264717481/24403200) (5856290411/536870400):=
  cover_leaf plan2_6_part1 plan2_6_part1_valid (by unfold Priced;decide +kernel)
def plan2_6_part2:Plan:=⟨(5856290411/536870400),(24536651/2236960),2,11,8,8,9,10,1,153481515,11501556,671305793,10000000000,71456111584000,(21539245036261/1126264229121228800),⟨593166035,84738005,84738005,0,0,251972854,0,25197285⟩⟩
theorem plan2_6_part2_valid:Valid plan2_6_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_6_part2_cover:Covers 8 8 9 10 1 (5856290411/536870400) (24536651/2236960):=
  cover_leaf plan2_6_part2 plan2_6_part2_valid (by unfold Priced;decide +kernel)
theorem plan2_6_cover:Covers 8 8 9 10 1 (264717481/24403200) (24536651/2236960):=
  (join plan2_6_part1_cover plan2_6_part2_cover)
def plan2_7_part1:Plan:=⟨(24536651/2236960),(5921302069/536870400),2,11,8,8,9,10,1,153354539,11565044,671305793,10000000000,71456111584000,(21533600064229/1126264229121228800),⟨0,0,0,0,0,251972854,0,25197285⟩⟩
theorem plan2_7_part1_valid:Valid plan2_7_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_7_part1_cover:Covers 8 8 9 10 1 (24536651/2236960) (5921302069/536870400):=
  cover_leaf plan2_7_part1 plan2_7_part1_valid (by unfold Priced;decide +kernel)
def plan2_7_part2:Plan:=⟨(5921302069/536870400),(2976903949/268435200),2,11,8,8,9,10,1,153227563,11628532,671305793,10000000000,71456111584000,(21527955092197/1126264229121228800),⟨0,0,0,0,0,251972854,0,25197285⟩⟩
theorem plan2_7_part2_valid:Valid plan2_7_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_7_part2_cover:Covers 8 8 9 10 1 (5921302069/536870400) (2976903949/268435200):=
  cover_leaf plan2_7_part2 plan2_7_part2_valid (by unfold Priced;decide +kernel)
theorem plan2_7_cover:Covers 8 8 9 10 1 (24536651/2236960) (2976903949/268435200):=
  (join plan2_7_part1_cover plan2_7_part2_cover)
def plan2_8:Plan:=⟨(2976903949/268435200),(1504704889/134217600),2,13,8,8,9,10,1,164796493,11755507,629728027,100000000000,820733333814400,(25203748736737/1056508313023283200),⟨0,0,0,0,0,1927083334,0,192708334⟩⟩
theorem plan2_8_valid:Valid plan2_8:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_8_cover:Covers 8 8 9 10 1 (2976903949/268435200) (1504704889/134217600):=
  cover_leaf plan2_8 plan2_8_valid (by unfold Priced;decide +kernel)
def plan2_9:Plan:=⟨(1504704889/134217600),(768605359/67108800),0,5,8,8,9,10,1,118228799,12009459,812045837,10000000000,41006666662400,(69220995733/10643647194726400),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_9_valid:Valid plan2_9:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_9_cover:Covers 8 8 9 10 1 (1504704889/134217600) (768605359/67108800):=
  cover_leaf plan2_9 plan2_9_valid (by unfold Priced;decide +kernel)
def plan2_10:Plan:=⟨(768605359/67108800),(200277797/16777200),0,5,8,8,9,10,1,118228799,12517363,801378544,10000000000,41006666662400,(69220995733/10503828851916800),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_10_valid:Valid plan2_10:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_10_cover:Covers 8 8 9 10 1 (768605359/67108800) (200277797/16777200):=
  cover_leaf plan2_10 plan2_10_valid (by unfold Priced;decide +kernel)
def plan2_11:Plan:=⟨(200277797/16777200),(38797271/2796200),0,5,8,8,9,10,1,118228799,14548977,763755050,10000000000,41006666662400,(69220995733/10010690191360000),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_11_valid:Valid plan2_11:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_11_cover:Covers 8 8 9 10 1 (200277797/16777200) (38797271/2796200):=
  cover_leaf plan2_11 plan2_11_valid (by unfold Priced;decide +kernel)
def plan2_12:Plan:=⟨(38797271/2796200),(74448821/4194300),0,5,8,8,9,10,1,118228799,18612206,696204508,10000000000,41006666662400,(69220995733/9125291727257600),⟨0,0,0,0,0,776041667,0,77604167⟩⟩
theorem plan2_12_valid:Valid plan2_12:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan2_12_cover:Covers 8 8 9 10 1 (38797271/2796200) (74448821/4194300):=
  cover_leaf plan2_12 plan2_12_valid (by unfold Priced;decide +kernel)
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):=(join (join (join plan2_0_cover (join plan2_1_cover plan2_2_cover)) (join plan2_3_cover (join plan2_4_cover plan2_5_cover))) (join (join plan2_6_cover (join plan2_7_cover plan2_8_cover)) (join (join plan2_9_cover plan2_10_cover) (join plan2_11_cover plan2_12_cover))))
def plan3_0:Plan:=⟨(9437173/1048575),(25515321/2796200),2,5,6,6,8,9,0,121879495,9568246,845822519,10000000000,45189999995200,(6347127171203/709527354946355200),⟨0,0,0,0,830113636,1883493230,150000000,16666667⟩⟩
theorem plan3_0_valid:Valid plan3_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan3_0_cover:Covers 6 6 8 9 0 (9437173/1048575) (25515321/2796200):=
  cover_leaf plan3_0 plan3_0_valid (by unfold Priced;decide +kernel)
def plan3_1:Plan:=⟨(25515321/2796200),(38797271/4194300),2,5,6,6,8,9,0,121617351,9699318,845822519,10000000000,45189999995200,(25345538092199/2838109419785420800),⟨0,0,0,0,830113636,830113636,150000000,16666667⟩⟩
theorem plan3_1_valid:Valid plan3_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan3_1_cover:Covers 6 6 8 9 0 (25515321/2796200) (38797271/4194300):=
  cover_leaf plan3_1 plan3_1_valid (by unfold Priced;decide +kernel)
def plan3_2:Plan:=⟨(38797271/4194300),(78643121/8388600),2,9,6,6,8,9,0,145000965,9830391,729505860,10000000000,61750000016000,(1226344830831/81593849243238400),⟨0,0,0,0,235535714,235535714,225000000,25000000⟩⟩
theorem plan3_2_valid:Valid plan3_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan3_2_cover:Covers 6 6 8 9 0 (38797271/4194300) (78643121/8388600):=
  cover_leaf plan3_2 plan3_2_valid (by unfold Priced;decide +kernel)
def plan3_3:Plan:=⟨(78643121/8388600),(19/2),2,9,6,6,8,9,0,144738821,9961463,727331470,10000000000,61750000016000,(3676954379853/244051943515750400),⟨0,0,0,0,235535714,235535714,225000000,25000000⟩⟩
theorem plan3_3_valid:Valid plan3_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan3_3_cover:Covers 6 6 8 9 0 (78643121/8388600) (19/2):=
  cover_leaf plan3_3 plan3_3_valid (by unfold Priced;decide +kernel)
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):=(join (join plan3_0_cover plan3_1_cover) (join plan3_2_cover plan3_3_cover))
end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
