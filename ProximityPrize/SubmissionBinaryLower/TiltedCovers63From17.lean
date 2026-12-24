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
def plan17_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,4,10,12,0,121499485,12713971,783369995,10000000000,50940000000000,(27445766594369/2628553522806784000),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan17_0L_valid:Valid plan17_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_0L_cover:Covers 10 4 10 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan17_0L plan17_0L_valid (by unfold Priced;decide +kernel)
def plan17_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,6,10,4,10,12,0,121237341,12845043,780863205,10000000000,50940000000000,(27431386685249/2620142131347456000),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan17_0R_valid:Valid plan17_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_0R_cover:Covers 10 4 10 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan17_0R plan17_0R_valid (by unfold Priced;decide +kernel)
theorem plan17_0_cover:Covers 10 4 10 12 0 (12582898/1048575) (51380171/4194300):=
 join plan17_0L_cover plan17_0R_cover
def plan17_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,10,12,0,138840589,12910579,704241523,10000000000,64270000000000,(2255617390989/147690151844249600),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_1L_valid:Valid plan17_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_1L_cover:Covers 10 4 10 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan17_1L plan17_1L_valid (by unfold Priced;decide +kernel)
def plan17_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,4,10,12,0,138709515,12976116,704241523,10000000000,64270000000000,(9020092733577/590760607376998400),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_1R_valid:Valid plan17_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_1R_cover:Covers 10 4 10 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan17_1R plan17_1R_valid (by unfold Priced;decide +kernel)
theorem plan17_1_cover:Covers 10 4 10 12 0 (51380171/4194300) (103808921/8388600):=
  join plan17_1L_cover plan17_1R_cover
def plan17_2_L:Plan:=⟨(103808921/8388600),(138761421/11184800),2,9,10,4,10,12,0,138643979,13008884,704241523,10000000000,64270000000000,(9018904336521/590760607376998400),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_2_L_valid:Valid plan17_2_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_2_L_cover:Covers 10 4 10 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf plan17_2_L plan17_2_L_valid (by unfold Priced;decide +kernel)
def plan17_2_R:Plan:=⟨(138761421/11184800),(208666421/16777200),2,9,10,4,10,12,0,138578443,13041652,704241523,10000000000,64270000000000,(1803543187893/118152121475399680),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_2_R_valid:Valid plan17_2_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_2_R_cover:Covers 10 4 10 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf plan17_2_R plan17_2_R_valid (by unfold Priced;decide +kernel)
theorem plan17_2_cover:Covers 10 4 10 12 0 (103808921/8388600) (208666421/16777200):=
  join plan17_2_L_cover plan17_2_R_cover
def plan17_3L:Plan:=⟨(208666421/16777200),(418381421/33554400),2,9,10,4,10,12,0,138512907,13074420,704241523,10000000000,64270000000000,(9016527542409/590760607376998400),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan17_3L_valid:Valid plan17_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_3L_cover:Covers 10 4 10 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf plan17_3L plan17_3L_valid (by unfold Priced;decide +kernel)
def plan17_3R:Plan:=⟨(418381421/33554400),(25/2),2,13,10,4,10,12,0,162093131,13107188,621705990,100000000000,842300000481600,(24989518697063/1043049568272384000),⟨23953125000,1531250001,2984375000,0,1277173914,0,2730298914,121093750⟩⟩
theorem plan17_3R_valid:Valid plan17_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan17_3R_cover:Covers 10 4 10 12 0 (418381421/33554400) (25/2):=
  cover_leaf plan17_3R plan17_3R_valid (by unfold Priced;decide +kernel)
theorem plan17_3_cover:Covers 10 4 10 12 0 (208666421/16777200) (25/2):=
  join plan17_3L_cover plan17_3R_cover
theorem cover17:Covers 10 4 10 12 0 (12582898/1048575) (25/2):=(join (join plan17_0_cover plan17_1_cover) (join plan17_2_cover plan17_3_cover))
def plan18_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,4,11,12,0,121499485,12713971,783369995,10000000000,50940000000000,(27445766594369/2628553522806784000),⟨1153125000,128125000,128125000,0,1209375000,1930802352,0,0⟩⟩
theorem plan18_0L_valid:Valid plan18_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_0L_cover:Covers 10 4 11 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan18_0L plan18_0L_valid (by unfold Priced;decide +kernel)
def plan18_0R_part1:Plan:=⟨(33903921/2796200),(40894421/3355440),2,9,10,4,11,12,0,139102733,12779507,706279854,10000000000,64270000000000,(150453719203/9874508055838720),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_0R_part1_valid:Valid plan18_0R_part1:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_0R_part1_cover:Covers 10 4 11 12 0 (33903921/2796200) (40894421/3355440):=
  cover_leaf plan18_0R_part1 plan18_0R_part1_valid (by unfold Priced;decide +kernel)
def plan18_0R_part2:Plan:=⟨(40894421/3355440),(51380171/4194300),2,9,10,4,11,12,0,138971661,12845043,704241523,10000000000,64270000000000,(2256211589517/147690151844249600),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_0R_part2_valid:Valid plan18_0R_part2:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_0R_part2_cover:Covers 10 4 11 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf plan18_0R_part2 plan18_0R_part2_valid (by unfold Priced;decide +kernel)
theorem plan18_0R_cover:Covers 10 4 11 12 0 (33903921/2796200) (51380171/4194300):=
  (join plan18_0R_part1_cover plan18_0R_part2_cover)
theorem plan18_0_cover:Covers 10 4 11 12 0 (12582898/1048575) (51380171/4194300):=
 join plan18_0L_cover plan18_0R_cover
def plan18_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,11,12,0,138840589,12910579,704241523,10000000000,64270000000000,(2255617390989/147690151844249600),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_1L_valid:Valid plan18_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_1L_cover:Covers 10 4 11 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan18_1L plan18_1L_valid (by unfold Priced;decide +kernel)
def plan18_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,4,11,12,0,138709515,12976116,704241523,10000000000,64270000000000,(9020092733577/590760607376998400),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_1R_valid:Valid plan18_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_1R_cover:Covers 10 4 11 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan18_1R plan18_1R_valid (by unfold Priced;decide +kernel)
theorem plan18_1_cover:Covers 10 4 11 12 0 (51380171/4194300) (103808921/8388600):=
  join plan18_1L_cover plan18_1R_cover
def plan18_2_L:Plan:=⟨(103808921/8388600),(138761421/11184800),2,9,10,4,11,12,0,138643979,13008884,704241523,10000000000,64270000000000,(9018904336521/590760607376998400),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_2_L_valid:Valid plan18_2_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_2_L_cover:Covers 10 4 11 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf plan18_2_L plan18_2_L_valid (by unfold Priced;decide +kernel)
def plan18_2_R:Plan:=⟨(138761421/11184800),(208666421/16777200),2,9,10,4,11,12,0,138578443,13041652,704241523,10000000000,64270000000000,(1803543187893/118152121475399680),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_2_R_valid:Valid plan18_2_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_2_R_cover:Covers 10 4 11 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf plan18_2_R plan18_2_R_valid (by unfold Priced;decide +kernel)
theorem plan18_2_cover:Covers 10 4 11 12 0 (103808921/8388600) (208666421/16777200):=
  join plan18_2_L_cover plan18_2_R_cover
def plan18_3L:Plan:=⟨(208666421/16777200),(418381421/33554400),2,9,10,4,11,12,0,138512907,13074420,704241523,10000000000,64270000000000,(9016527542409/590760607376998400),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem plan18_3L_valid:Valid plan18_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_3L_cover:Covers 10 4 11 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf plan18_3L plan18_3L_valid (by unfold Priced;decide +kernel)
def plan18_3R:Plan:=⟨(418381421/33554400),(25/2),2,13,10,4,11,12,0,162093131,13107188,621705990,100000000000,842300000481600,(24989518697063/1043049568272384000),⟨23953125000,1531250001,2984375000,0,1277173914,2730298914,0,121093750⟩⟩
theorem plan18_3R_valid:Valid plan18_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan18_3R_cover:Covers 10 4 11 12 0 (418381421/33554400) (25/2):=
  cover_leaf plan18_3R plan18_3R_valid (by unfold Priced;decide +kernel)
theorem plan18_3_cover:Covers 10 4 11 12 0 (208666421/16777200) (25/2):=
  join plan18_3L_cover plan18_3R_cover
theorem cover18:Covers 10 4 11 12 0 (12582898/1048575) (25/2):=(join (join plan18_0_cover plan18_1_cover) (join plan18_2_cover plan18_3_cover))
def plan19_0L:Plan:=⟨(12582898/1048575),(33903921/2796200),2,6,10,4,9,12,0,121499485,12713971,783369995,10000000000,50940000000000,(27445766594369/2628553522806784000),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan19_0L_valid:Valid plan19_0L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_0L_cover:Covers 10 4 9 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf plan19_0L plan19_0L_valid (by unfold Priced;decide +kernel)
def plan19_0R:Plan:=⟨(33903921/2796200),(51380171/4194300),2,6,10,4,9,12,0,121237341,12845043,780863205,10000000000,50940000000000,(27431386685249/2620142131347456000),⟨1153125000,128125000,128125000,0,1209375000,0,1209375000,0⟩⟩
theorem plan19_0R_valid:Valid plan19_0R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_0R_cover:Covers 10 4 9 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf plan19_0R plan19_0R_valid (by unfold Priced;decide +kernel)
theorem plan19_0_cover:Covers 10 4 9 12 0 (12582898/1048575) (51380171/4194300):=
 join plan19_0L_cover plan19_0R_cover
def plan19_1L:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,9,12,0,138840589,12910579,704241523,10000000000,64270000000000,(2255617390989/147690151844249600),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_1L_valid:Valid plan19_1L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_1L_cover:Covers 10 4 9 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf plan19_1L plan19_1L_valid (by unfold Priced;decide +kernel)
def plan19_1R:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,4,9,12,0,138709515,12976116,704241523,10000000000,64270000000000,(9020092733577/590760607376998400),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_1R_valid:Valid plan19_1R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_1R_cover:Covers 10 4 9 12 0 (68856421/5592400) (103808921/8388600):=
  cover_leaf plan19_1R plan19_1R_valid (by unfold Priced;decide +kernel)
theorem plan19_1_cover:Covers 10 4 9 12 0 (51380171/4194300) (103808921/8388600):=
  join plan19_1L_cover plan19_1R_cover
def plan19_2_L:Plan:=⟨(103808921/8388600),(138761421/11184800),2,9,10,4,9,12,0,138643979,13008884,704241523,10000000000,64270000000000,(9018904336521/590760607376998400),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_2_L_valid:Valid plan19_2_L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_2_L_cover:Covers 10 4 9 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf plan19_2_L plan19_2_L_valid (by unfold Priced;decide +kernel)
def plan19_2_R:Plan:=⟨(138761421/11184800),(208666421/16777200),2,9,10,4,9,12,0,138578443,13041652,704241523,10000000000,64270000000000,(1803543187893/118152121475399680),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_2_R_valid:Valid plan19_2_R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_2_R_cover:Covers 10 4 9 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf plan19_2_R plan19_2_R_valid (by unfold Priced;decide +kernel)
theorem plan19_2_cover:Covers 10 4 9 12 0 (103808921/8388600) (208666421/16777200):=
  join plan19_2_L_cover plan19_2_R_cover
def plan19_3L:Plan:=⟨(208666421/16777200),(418381421/33554400),2,9,10,4,9,12,0,138512907,13074420,704241523,10000000000,64270000000000,(9016527542409/590760607376998400),⟨1739062500,153125000,204687500,0,595000000,0,646562500,4296875⟩⟩
theorem plan19_3L_valid:Valid plan19_3L:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_3L_cover:Covers 10 4 9 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf plan19_3L plan19_3L_valid (by unfold Priced;decide +kernel)
def plan19_3R:Plan:=⟨(418381421/33554400),(25/2),2,13,10,4,9,12,0,162093131,13107188,621705990,100000000000,842300000481600,(24989518697063/1043049568272384000),⟨23953125000,1531250001,2984375000,0,1277173914,0,2730298914,121093750⟩⟩
theorem plan19_3R_valid:Valid plan19_3R:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem plan19_3R_cover:Covers 10 4 9 12 0 (418381421/33554400) (25/2):=
  cover_leaf plan19_3R plan19_3R_valid (by unfold Priced;decide +kernel)
theorem plan19_3_cover:Covers 10 4 9 12 0 (208666421/16777200) (25/2):=
  join plan19_3L_cover plan19_3R_cover
theorem cover19:Covers 10 4 9 12 0 (12582898/1048575) (25/2):=(join (join plan19_0_cover plan19_1_cover) (join plan19_2_cover plan19_3_cover))
end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
