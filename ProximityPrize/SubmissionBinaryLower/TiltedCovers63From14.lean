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
def plan14_0:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,6,8,10,1,119782345,10616821,834255689,10000000000,46140624993600,(12608891401179/1399648789358182400),⟨1271679687,171289062,195507812,0,1178125000,36328125,1202343750,6054688⟩⟩
theorem plan14_0_valid:Valid plan14_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_0_cover:Covers 8 6 8 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf plan14_0 plan14_0_valid (by unfold Priced;decide +kernel)
def plan14_1_L:Plan:=⟨(28311521/2796200),(34183541/3355440),2,9,8,6,8,10,1,143297033,10682357,723021347,10000000000,62826875457600,(914421249379/60651426556149760),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_1_L_valid:Valid plan14_1_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_1_L_cover:Covers 8 6 8 10 1 (28311521/2796200) (34183541/3355440):=
  cover_leaf plan14_1_L plan14_1_L_valid (by unfold Priced;decide +kernel)
def plan14_1_R:Plan:=⟨(34183541/3355440),(42991571/4194300),2,9,8,6,8,10,1,143165961,10747893,720885384,10000000000,62826875457600,(4570843957999/302361244965273600),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_1_R_valid:Valid plan14_1_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_1_R_cover:Covers 8 6 8 10 1 (34183541/3355440) (42991571/4194300):=
  cover_leaf plan14_1_R plan14_1_R_valid (by unfold Priced;decide +kernel)
theorem plan14_1_cover:Covers 8 6 8 10 1 (28311521/2796200) (42991571/4194300):=
  join plan14_1_L_cover plan14_1_R_cover
def plan14_2L:Plan:=⟨(42991571/4194300),(57671621/5592400),2,9,8,6,8,10,1,143034889,10813429,720885384,10000000000,62826875457600,(507731296567/33595693885030400),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_2L_valid:Valid plan14_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_2L_cover:Covers 8 6 8 10 1 (42991571/4194300) (57671621/5592400):=
  cover_leaf plan14_2L plan14_2L_valid (by unfold Priced;decide +kernel)
def plan14_2R:Plan:=⟨(57671621/5592400),(87031721/8388600),2,9,8,6,8,10,1,142903815,10878966,720885384,10000000000,62826875457600,(2284159680473/151180622482636800),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_2R_valid:Valid plan14_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_2R_cover:Covers 8 6 8 10 1 (57671621/5592400) (87031721/8388600):=
  cover_leaf plan14_2R plan14_2R_valid (by unfold Priced;decide +kernel)
theorem plan14_2_cover:Covers 8 6 8 10 1 (42991571/4194300) (87031721/8388600):=
  join plan14_2L_cover plan14_2R_cover
def plan14_3a:Plan:=⟨(87031721/8388600),(175112021/16777200),2,9,8,6,8,10,1,142772743,10944502,720885384,10000000000,62826875457600,(30447047147/2015741633101824),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem plan14_3a_valid:Valid plan14_3a:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_3a_cover:Covers 8 6 8 10 1 (87031721/8388600) (175112021/16777200):=
  cover_leaf plan14_3a plan14_3a_valid (by unfold Priced;decide +kernel)
def plan14_3b:Plan:=⟨(175112021/16777200),(21/2),2,13,8,6,8,10,1,166287431,11010038,634641394,100000000000,821118750480000,(253075775869/10647515749679104),⟨15271484375,2181640626,2181640626,0,0,2167968751,0,216796875⟩⟩
theorem plan14_3b_valid:Valid plan14_3b:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan14_3b_cover:Covers 8 6 8 10 1 (175112021/16777200) (21/2):=
  cover_leaf plan14_3b plan14_3b_valid (by unfold Priced;decide +kernel)
theorem cover14:Covers 8 6 8 10 1 (10485748/1048575) (21/2):=(join (join plan14_0_cover plan14_1_cover) (join plan14_2_cover (join plan14_3a_cover plan14_3b_cover)))
def plan15_0:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,6,9,10,1,119782345,10616821,834255689,10000000000,46198749987200,(12608891401179/1399648789358182400),⟨1253515625,153125000,213671875,0,1178125000,1822555730,0,6054688⟩⟩
theorem plan15_0_valid:Valid plan15_0:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_0_cover:Covers 8 6 9 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf plan15_0 plan15_0_valid (by unfold Priced;decide +kernel)
def plan15_1L:Plan:=⟨(28311521/2796200),(34183541/3355440),2,5,8,6,9,10,1,119651273,10682357,834255689,10000000000,46198749987200,(12605357568987/1399648789358182400),⟨1253515625,153125000,213671875,0,1238671875,1238671875,0,6054688⟩⟩
theorem plan15_1L_valid:Valid plan15_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_1L_cover:Covers 8 6 9 10 1 (28311521/2796200) (34183541/3355440):=
  cover_leaf plan15_1L plan15_1L_valid (by unfold Priced;decide +kernel)
def plan15_1R_L:Plan:=⟨(34183541/3355440),(114294663/11184800),2,5,8,6,9,10,1,119585737,10715125,834255689,10000000000,46198749987200,(12603590652891/1399648789358182400),⟨1253515625,153125000,213671875,0,1238671875,1238671875,0,6054688⟩⟩
theorem plan15_1R_L_valid:Valid plan15_1R_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_1R_L_cover:Covers 8 6 9 10 1 (34183541/3355440) (114294663/11184800):=
  cover_leaf plan15_1R_L plan15_1R_L_valid (by unfold Priced;decide +kernel)
def plan15_1R_R:Plan:=⟨(114294663/11184800),(42991571/4194300),2,5,8,6,9,10,1,119520201,10747893,834255689,10000000000,46198749987200,(25176314514689/2799297578716364800),⟨1253515625,153125000,213671875,0,1238671875,1238671875,0,6054688⟩⟩
theorem plan15_1R_R_valid:Valid plan15_1R_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_1R_R_cover:Covers 8 6 9 10 1 (114294663/11184800) (42991571/4194300):=
  cover_leaf plan15_1R_R plan15_1R_R_valid (by unfold Priced;decide +kernel)
theorem plan15_1R_cover:Covers 8 6 9 10 1 (34183541/3355440) (42991571/4194300):=
  join plan15_1R_L_cover plan15_1R_R_cover
theorem plan15_1_cover:Covers 8 6 9 10 1 (28311521/2796200) (42991571/4194300):=
  join plan15_1L_cover plan15_1R_cover
def plan15_2L:Plan:=⟨(42991571/4194300),(57671621/5592400),2,11,8,6,9,10,1,154857769,10813429,676892264,10000000000,72433750240000,(43247782864749/2271273544371404800),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_2L_valid:Valid plan15_2L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_2L_cover:Covers 8 6 9 10 1 (42991571/4194300) (57671621/5592400):=
  cover_leaf plan15_2L plan15_2L_valid (by unfold Priced;decide +kernel)
def plan15_2R:Plan:=⟨(57671621/5592400),(87031721/8388600),2,11,8,6,9,10,1,154726695,10878966,675019805,10000000000,72433750240000,(8647194331107/452998122910515200),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_2R_valid:Valid plan15_2R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_2R_cover:Covers 8 6 9 10 1 (57671621/5592400) (87031721/8388600):=
  cover_leaf plan15_2R plan15_2R_valid (by unfold Priced;decide +kernel)
theorem plan15_2_cover:Covers 8 6 9 10 1 (42991571/4194300) (87031721/8388600):=
  join plan15_2L_cover plan15_2R_cover
def plan15_3990:Plan:=⟨(87031721/8388600),(175112021/16777200),2,11,8,6,9,10,1,154595623,10944502,675019805,10000000000,72433750240000,(1490488297467/78103124639744000),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_3990_valid:Valid plan15_3990:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_3990_cover:Covers 8 6 9 10 1 (87031721/8388600) (175112021/16777200):=
  cover_leaf plan15_3990 plan15_3990_valid (by unfold Priced;decide +kernel)
def plan15_3991_part1:Plan:=⟨(175112021/16777200),(351440393/33554400),2,11,8,6,9,10,1,154519601,10982513,675019805,10000000000,72433750240000,(43217310208101/2264990614552576000),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_3991_part1_valid:Valid plan15_3991_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_3991_part1_cover:Covers 8 6 9 10 1 (175112021/16777200) (351440393/33554400):=
  cover_leaf plan15_3991_part1 plan15_3991_part1_valid (by unfold Priced;decide +kernel)
def plan15_3991_part2:Plan:=⟨(351440393/33554400),(10510/1000),2,11,8,6,9,10,1,154443579,11020524,675019805,10000000000,72433750240000,(1004894413713/52674200338432000),⟨1605078125,153125000,330859375,0,354966518,354966518,0,17773437⟩⟩
theorem plan15_3991_part2_valid:Valid plan15_3991_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan15_3991_part2_cover:Covers 8 6 9 10 1 (351440393/33554400) (10510/1000):=
  cover_leaf plan15_3991_part2 plan15_3991_part2_valid (by unfold Priced;decide +kernel)
theorem plan15_3991_cover:Covers 8 6 9 10 1 (175112021/16777200) (10510/1000):=
  (join plan15_3991_part1_cover plan15_3991_part2_cover)
theorem plan15_3_cover:Covers 8 6 9 10 1 (87031721/8388600) (10510/1000):=
 join plan15_3990_cover plan15_3991_cover
theorem cover15:Covers 8 6 9 10 1 (10485748/1048575) (10510/1000):=(join (join plan15_0_cover plan15_1_cover) (join plan15_2_cover plan15_3_cover))
def plan16_0L:Plan:=⟨(6291448/1048575),(105770743/17318400),2,5,4,4,5,6,0,128207811,6404088,882530992,10000000000,44122000000000,(12969986279143/1480641307947827200),⟨241875000,0,241875000,0,538636364,1908618391,0,40312500⟩⟩
theorem plan16_0L_valid:Valid plan16_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_0L_cover:Covers 4 4 5 6 0 (6291448/1048575) (105770743/17318400):=
  cover_leaf plan16_0L plan16_0L_valid (by unfold Priced;decide +kernel)
def plan16_0R:Plan:=⟨(105770743/17318400),(111218823/17895680),2,5,4,4,5,6,0,127982531,6516728,882530992,10000000000,44122000000000,(12963019044583/1480641307947827200),⟨241875000,0,241875000,0,780511364,780511364,0,40312500⟩⟩
theorem plan16_0R_valid:Valid plan16_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_0R_cover:Covers 4 4 5 6 0 (105770743/17318400) (111218823/17895680):=
  cover_leaf plan16_0R plan16_0R_valid (by unfold Priced;decide +kernel)
theorem plan16_0_cover:Covers 4 4 5 6 0 (6291448/1048575) (111218823/17895680):=
 join plan16_0L_cover plan16_0R_cover
def plan16_1:Plan:=⟨(111218823/17895680),(3394236347/536870400),2,13,4,4,5,6,0,175048771,6629368,663999042,100000000000,793220000480000,(619421980163/26523941312921600),⟨3918749999,0,3918750000,0,0,3918750001,0,653125001⟩⟩
theorem plan16_1_valid:Valid plan16_1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_1_cover:Covers 4 4 5 6 0 (111218823/17895680) (3394236347/536870400):=
  cover_leaf plan16_1 plan16_1_valid (by unfold Priced;decide +kernel)
def plan16_2:Plan:=⟨(3394236347/536870400),(862977001/134217600),2,9,4,4,5,6,0,151177731,6742008,756650334,10000000000,60442000028800,(391207018551/26446846020812800),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem plan16_2_valid:Valid plan16_2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_2_cover:Covers 4 4 5 6 0 (3394236347/536870400) (862977001/134217600):=
  cover_leaf plan16_2 plan16_2_valid (by unfold Priced;decide +kernel)
def plan16_3:Plan:=⟨(862977001/134217600),(1169859887/178956800),2,9,4,4,5,6,0,150952451,6854648,754311378,10000000000,60442000028800,(1874614108121/126552449199636480),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem plan16_3_valid:Valid plan16_3:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_3_cover:Covers 4 4 5 6 0 (862977001/134217600) (1169859887/178956800):=
  cover_leaf plan16_3 plan16_3_valid (by unfold Priced;decide +kernel)
def plan16_4:Plan:=⟨(1169859887/178956800),(1783625659/268435200),2,9,4,4,5,6,0,150727171,6967288,754311378,10000000000,60442000028800,(624551366643/42184149733212160),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem plan16_4_valid:Valid plan16_4:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_4_cover:Covers 4 4 5 6 0 (1169859887/178956800) (1783625659/268435200):=
  cover_leaf plan16_4 plan16_4_valid (by unfold Priced;decide +kernel)
def plan16_5:Plan:=⟨(1783625659/268435200),(153441443/22369600),0,5,4,4,5,6,0,118228799,7192568,926071513,10000000000,36194000000000,(69220995733/12138204535193600),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem plan16_5_valid:Valid plan16_5:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_5_cover:Covers 4 4 5 6 0 (1783625659/268435200) (153441443/22369600):=
  cover_leaf plan16_5 plan16_5_valid (by unfold Priced;decide +kernel)
def plan16_6:Plan:=⟨(153441443/22369600),(258997993/33554400),0,5,4,4,5,6,0,118228799,8093688,902106582,10000000000,36194000000000,(69220995733/11824091391590400),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem plan16_6_valid:Valid plan16_6:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_6_cover:Covers 4 4 5 6 0 (153441443/22369600) (258997993/33554400):=
  cover_leaf plan16_6 plan16_6_valid (by unfold Priced;decide +kernel)
def plan16_7:Plan:=⟨(258997993/33554400),(151/16),0,5,4,4,5,6,0,118228799,9895927,857714602,10000000000,36194000000000,(69220995733/11242236831334400),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem plan16_7_valid:Valid plan16_7:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan16_7_cover:Covers 4 4 5 6 0 (258997993/33554400) (151/16):=
  cover_leaf plan16_7 plan16_7_valid (by unfold Priced;decide +kernel)
theorem cover16:Covers 4 4 5 6 0 (6291448/1048575) (151/16):=(join (join (join plan16_0_cover plan16_1_cover) (join plan16_2_cover plan16_3_cover)) (join (join plan16_4_cover plan16_5_cover) (join plan16_6_cover plan16_7_cover)))
end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
